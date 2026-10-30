module

public import SFLean.W.SLW006.Partition

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.SLW006
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem displacement_from_lift (hex : LiftExistsStatement)
    (huniq : LiftDisplacementUniqueStatement) (L : Length)
    (x : C(Time, Torus L)) (z : C(Time, R3)) (hz : isLift L x z) :
    displacement L x = z oneTime - z zeroTime := by
  exact huniq L x (liftedPath L x) z (Classical.epsilon_spec (hex L x)) hz

theorem winding_of_joins (hs : ScheduleStatement)
    (hex : LiftExistsStatement) (huniq : LiftDisplacementUniqueStatement)
    (N : ℕ) (L : Length) (β δ : Duration) (hδ : δ.val ≤ β.val)
    (p : Pieces N (Torus L) β δ) (x : SlabPath N (Torus L))
    (hj : Joins β δ p x) (π : PermCode N) :
    winding N L (π, x) = ∑ j, winding N L (p j) := by
  classical
  choose z hz using fun i : Fin N => hex L (particlePath N L x i)
  have hwhole (i : Fin N) :
      displacement L (particlePath N L x i) = z i oneTime - z i zeroTime :=
    displacement_from_lift hex huniq L _ (z i) (hz i)
  have hpart (j : Fin (slabCount β δ)) (i : Fin N) :
      displacement L (particlePath N L (p j).2 (prefixPermutation p j.val i)) =
        z i (globalTime β δ j oneTime) - z i (globalTime β δ j zeroTime) := by
    let q : C(Time, R3) :=
      ⟨fun u => z i (globalTime β δ j u), by
        apply (z i).continuous.comp
        unfold globalTime clampTime
        fun_prop⟩
    apply displacement_from_lift hex huniq L _ q
    intro u c
    exact (hz i (globalTime β δ j u) c).trans (congrArg (fun v => v c) (hj j u i))
  have hsum (j : Fin (slabCount β δ)) :
      (∑ i, displacement L (particlePath N L (p j).2 i)) =
        ∑ i, (z i (globalTime β δ j oneTime) - z i (globalTime β δ j zeroTime)) := by
    rw [← Equiv.sum_comp (prefixPermutation p j.val)]
    exact Finset.sum_congr rfl (fun i _ => hpart j i)
  simp only [winding, hwhole, hsum, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ =>
    (sum_boundary_increments hs β δ hδ (z i)).symm)

theorem torus_piece_additivity (hs : ScheduleStatement) (hg : CatGluingStatement)
    (he : EndpointSupportStatement) (hex : LiftExistsStatement)
    (huniq : LiftDisplacementUniqueStatement)
    (N : ℕ) (L : Length) (a : ℝ) (hstand : TorusStanding N L a)
    (β δ : Duration) (hδ : δ.val ≤ β.val) :
    ∀ᵐ w ∂decomposedLaw (torusGas N L a) β δ,
      (torusGas N L a).piece (Cat (torusGas N L a) β δ w) =
        ∑ j, (torusGas N L a).piece (w.2 j) := by
  filter_upwards [he.1 N L a hstand β δ hδ] with w hw
  exact winding_of_joins hs hex huniq N L β δ hδ w.2
    (catPath (torusGas N L a) β δ w)
    (hg N (Torus L) (torusGas N L a) β δ hδ hs w hw) _

end SFLean.Full.W.SLW006
