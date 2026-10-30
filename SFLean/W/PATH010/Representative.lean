module

public import SFLean.Full.Defs.Paths.BridgeNodes
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.PATH010

open SFLean.Full.Defs.Paths

theorem coe_lattice_shift (L : Length) (x : ℝ) (k : ℤ) :
    ((x + L.val * (k : ℝ) : ℝ) : AddCircle L.val) = (x : AddCircle L.val) := by
  rw [AddCircle.coe_add, show ((L.val * (k : ℝ) : ℝ) : AddCircle L.val) = 0 from
    (AddCircle.coe_eq_zero_iff L.val).2 ⟨k, by simp [zsmul_eq_mul, mul_comm]⟩, add_zero]

theorem exists_lattice_shift (N : ℕ) (L : Length) (X X' : Start N)
    (h : projectConfiguration N L X = projectConfiguration N L X') :
    ∃ k : Sector N, X' = liftedEndpoint N L X k := by
  have hcoord (i : Fin N) (c : Fin 3) : ∃ k : ℤ, X' i c = X i c + L.val * (k : ℝ) := by
    have hc : (X' i c : AddCircle L.val) = (X i c : AddCircle L.val) :=
      (congrFun (congrFun h i) c).symm
    have hz : ((X' i c - X i c : ℝ) : AddCircle L.val) = 0 := by
      rw [AddCircle.coe_sub, hc, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff L.val).1 hz
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul, mul_comm] at hk
    exact (eq_add_of_sub_eq hk.symm).trans (add_comm _ _)
  choose k hk using hcoord
  refine ⟨k, ?_⟩
  funext i
  ext c
  exact hk i c

theorem continuous_projectedPath (N : ℕ) (L : Length) : Continuous (projectedPath N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => projectConfiguration N L (p.1 p.2))
  unfold projectConfiguration project
  fun_prop

theorem projected_euclideanPaths_lattice_shift (N : ℕ) (L : Length) (β : Duration)
    (X Y : Start N) (k : Sector N) (ω : Direction N → Noise) :
    projectedPath N L (euclideanPaths N β (liftedEndpoint N L X k) (liftedEndpoint N L Y k) ω) =
      projectedPath N L (euclideanPaths N β X Y ω) := by
  ext t i c
  change (((X i c + L.val * (k i c : ℝ)) +
      t.val * ((Y i c + L.val * (k i c : ℝ)) - (X i c + L.val * (k i c : ℝ))) +
      Real.sqrt (2 * β.val) * bridge (ω (i,c)) t : ℝ) : AddCircle L.val) =
    ((X i c + t.val * (Y i c - X i c) +
      Real.sqrt (2 * β.val) * bridge (ω (i,c)) t : ℝ) : AddCircle L.val)
  rw [add_sub_add_right_eq_sub]
  rw [show X i c + L.val * (k i c : ℝ) + t.val * (Y i c - X i c) +
      Real.sqrt (2 * β.val) * bridge (ω (i,c)) t =
    (X i c + t.val * (Y i c - X i c) + Real.sqrt (2 * β.val) * bridge (ω (i,c)) t) +
      L.val * (k i c : ℝ) by ring]
  exact coe_lattice_shift L _ _

theorem projected_euclideanBridge_lattice_shift (N : ℕ) (L : Length) (β : Duration)
    (X Y : Start N) (k : Sector N) :
    (euclideanBridge N β (liftedEndpoint N L X k) (liftedEndpoint N L Y k)).map
        (projectedPath N L) =
      (euclideanBridge N β X Y).map (projectedPath N L) := by
  have hm := (continuous_projectedPath N L).measurable
  have hw : endpointWeight N β (liftedEndpoint N L X k) (liftedEndpoint N L Y k) =
      endpointWeight N β X Y := by
    simp only [endpointWeight, liftedEndpoint, add_sub_add_right_eq_sub]
  unfold euclideanBridge
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable, hw]
  congr 1
  unfold normalizedEuclideanBridge
  rw [Measure.map_map hm (measurable_euclideanPaths N β _ _),
    Measure.map_map hm (measurable_euclideanPaths N β X Y)]
  congr 1
  funext ω
  exact projected_euclideanPaths_lattice_shift N L β X Y k ω

theorem liftedEndpoint_add (N : ℕ) (L : Length) (Y : Start N) (a b : Sector N) :
    liftedEndpoint N L (liftedEndpoint N L Y a) b = liftedEndpoint N L Y (a + b) := by
  funext i
  ext c
  change Y i c + L.val * (a i c : ℝ) + L.val * (b i c : ℝ) =
    Y i c + L.val * ((a + b) i c : ℝ)
  simp only [Pi.add_apply, Int.cast_add]
  ring

theorem torusBridge_lattice_shift (N : ℕ) (L : Length) (β : Duration)
    (X Y : Start N) (a b : Sector N) :
    torusBridge N L β (liftedEndpoint N L X a) (liftedEndpoint N L Y b) =
      torusBridge N L β X Y := by
  let e : Sector N ≃ Sector N := Equiv.addRight (b - a)
  unfold torusBridge
  rw [← Measure.sum_comp_equiv e (fun k : Sector N =>
    (euclideanBridge N β X (liftedEndpoint N L Y k)).map (projectedPath N L))]
  congr 1
  funext k
  have hy : liftedEndpoint N L (liftedEndpoint N L Y b) k =
      liftedEndpoint N L (liftedEndpoint N L Y (e k)) a := by
    rw [liftedEndpoint_add, liftedEndpoint_add]
    congr 1
    change b + k = (k + (b - a)) + a
    rw [add_assoc, sub_add_cancel, add_comm]
  change (euclideanBridge N β (liftedEndpoint N L X a)
    (liftedEndpoint N L (liftedEndpoint N L Y b) k)).map (projectedPath N L) =
      (euclideanBridge N β X (liftedEndpoint N L Y (e k))).map (projectedPath N L)
  rw [hy]
  exact projected_euclideanBridge_lattice_shift N L β X (liftedEndpoint N L Y (e k)) a

theorem BridgeRepresentativeStatement_holds :
    SFLean.Full.Defs.Paths.BridgeRepresentativeStatement := by
  intro N L β X Y X' Y' hX hY
  obtain ⟨a, rfl⟩ := exists_lattice_shift N L X X' hX
  obtain ⟨b, rfl⟩ := exists_lattice_shift N L Y Y' hY
  exact (torusBridge_lattice_shift N L β X Y a b).symm

end SFLean.Full.W.PATH010
