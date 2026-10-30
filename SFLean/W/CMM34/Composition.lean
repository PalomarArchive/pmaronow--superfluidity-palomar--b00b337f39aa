module

public import SFLean.W.AMM34.Composition

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM34
open SFLean.Full.Defs.Paths (R3 Start Duration)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib
open SFLean.Full.W.AMM34

attribute [local irreducible] SFLean.Full.Defs.Paths.euclideanBridge

theorem container_auxiliary_composition (U : Set R3) (A : Finset Site) (n : ℕ)
    (s t : Duration) (x z : R3) :
    (∫⁻ y, auxiliaryKernel (.container U) A n s.val x y *
      auxiliaryKernel (.container U) A n t.val y z
        ∂AMM34.singlePosition (.container U)) =
      auxiliaryKernel (.container U) A n (s.val+t.val) x z := by
  let O := neighborhood (.container U) A n
  let X : Start 1 := fun _ => x
  let Z : Start 1 := fun _ => z
  have h := region_euclidean_split O
    (SFLean.Full.W.F2SAN005.neighborhood_open (.container U) A n) s t X Z
  have hs : auxiliaryKernel (.container U) A n s.val x = fun y =>
      SFLean.Full.Defs.Paths.euclideanBridge 1 s X (fun _ => y)
        (regionSurvival O) := by
    funext y
    simp only [auxiliaryKernel, freeBridge, duration_val]
    rfl
  have ht (y : R3) : auxiliaryKernel (.container U) A n t.val y z =
      SFLean.Full.Defs.Paths.euclideanBridge 1 t (fun _ => y) Z
        (regionSurvival O) := by
    simp only [auxiliaryKernel, freeBridge, duration_val]
    rfl
  have hst : auxiliaryKernel (.container U) A n (s.val+t.val) x z =
      SFLean.Full.Defs.Paths.euclideanBridge 1
        (SFLean.Full.Defs.Paths.addDuration s t) X Z (regionSurvival O) := by
    change auxiliaryKernel (.container U) A n
      (SFLean.Full.Defs.Paths.addDuration s t).val x z = _
    simp only [auxiliaryKernel, freeBridge, duration_val]
    rfl
  simp_rw [hs, ht, hst]
  rw [← lintegral_position_one (.container U)]
  change (∫⁻ Y, SFLean.Full.Defs.Paths.euclideanBridge 1 s X (fun _ => Y 0)
      (regionSurvival O) *
    SFLean.Full.Defs.Paths.euclideanBridge 1 t (fun _ => Y 0) Z
      (regionSurvival O) ∂SFLean.Full.Defs.Paths.configurationLebesgue 1) = _
  simp_rw [fin_one_const]
  exact h

theorem auxiliary_composition (g : Geometry) (A : Finset Site) (n : ℕ)
    (s t : Duration) (x z : R3) :
    (∫⁻ y, auxiliaryKernel g A n s.val x y * auxiliaryKernel g A n t.val y z
      ∂AMM34.singlePosition g) = auxiliaryKernel g A n (s.val+t.val) x z := by
  cases g with
  | torus L => exact torus_auxiliary_composition L A n s t x z
  | container U => exact container_auxiliary_composition U A n s t x z

end SFLean.Full.W.CMM34
