module

public import SFLean.W.SGW016.Transfer

@[expose] public section

set_option maxHeartbeats 800000

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.W.SGW016
open SFLean.SkeletonB

variable (S : SurgeryModel)

def listRouter : SFLean.Surgery.RouteMap S.geom (List S.Cell) :=
  ⟨fun _ _ => none, id⟩

theorem astar_list (Rc : ℕ) (V : Finset S.Cell) (Γ Γ' : S.Skel) :
    SFLean.Surgery.Astar S.router Rc V Γ Γ' =
      SFLean.Surgery.Astar (listRouter S) Rc V
        (S.router.skelCells Γ) (S.router.skelCells Γ') := rfl

def envelope (a : ℕ) (ε c : ℝ) (x : S.X) (z : S.Skel × S.Skel) : ℝ :=
  Real.exp (2*ε*SFLean.Surgery.encounter S.geom S.cmp.R
    (S.router.skelCells z.1) (S.router.skelCells z.2) +
    2*c*SFLean.Surgery.Astar S.router S.cmp.Rc (S.vulnerable a x) z.1 z.2)-1

theorem envelope_nonneg (a : ℕ) {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (x : S.X) (z : S.Skel × S.Skel) : 0 ≤ envelope S a ε c x z := by
  apply sub_nonneg.mpr
  apply Real.one_le_exp
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε) (Nat.cast_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) hc) (Nat.cast_nonneg _))

theorem envelope_measurable (r : RouteConstants) (K : ℕ) (hh : H5 S r K)
    (a : ℕ) (ε c : ℝ) : Measurable (Function.uncurry (envelope S a ε c)) := by
  rcases hh with ⟨_, hcell, henv, _, _, _, _, _, _, _, hlist, _, hv, _⟩
  letI := hcell
  letI : MeasurableSpace (List S.Cell) := ⊤
  have hs : Measurable S.router.skelCells := measurable_to_countable' hlist
  letI : MeasurableSingletonClass (Finset S.Cell) :=
    henv.symm ▸ (inferInstance : @MeasurableSingletonClass (Finset S.Cell) ⊤)
  have hd : Measurable (fun z : S.X × (S.Skel × S.Skel) =>
      (S.vulnerable a z.1, (S.router.skelCells z.2.1, S.router.skelCells z.2.2))) :=
    ((hv a).comp measurable_fst).prodMk
      ((hs.comp (measurable_fst.comp measurable_snd)).prodMk
        (hs.comp (measurable_snd.comp measurable_snd)))
  have ht := (measurable_of_countable (fun z : Finset S.Cell × (List S.Cell × List S.Cell) =>
    Real.exp (2*ε*SFLean.Surgery.encounter S.geom S.cmp.R z.2.1 z.2.2 +
      2*c*SFLean.Surgery.Astar (listRouter S) S.cmp.Rc z.1 z.2.1 z.2.2)-1)).comp hd
  convert! ht using 1


theorem group_mixture (hc : S.ConstructionLaws) (hp : IsProbabilityMeasure S.skelLaw)
    (a : ℕ) (ha : a ∈ Finset.Icc 1 S.m) :
    SFLean.Variance.mixture S.skelLaw (S.QFamily a) = S.QGroup a := by
  letI := hp
  letI : IsFiniteKernel (S.accepted a) :=
    ⟨⟨1, ENNReal.one_lt_top, (hc.1 a ha).1⟩⟩
  exact (SFLean.Variance.completion_mixture_final S.skelLaw (S.accepted a)
    (hc.1 a ha).1).2

end SFLean.Full.W.SGW016
