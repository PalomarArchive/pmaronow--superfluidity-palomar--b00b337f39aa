module

public import SFLean.Full.Operators.Fix.PathSplits
public import SFLean.W.FOX006.ConfigurationLaws
public import SFLean.W.PATH005.Normalizer
public import SFLean.W.PATH013.Domains
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.FOX006
open SFLean.Full.Operators SFLean.Full.Operators.Fix

attribute [local irreducible] Defs.Paths.euclideanBridge Defs.Paths.rawContainerBose

theorem containerBridge_zero_outside (N : ℕ) (L : Defs.Paths.Length)
    (a : ℝ) (U : Set R3) (β : Defs.Paths.Duration) (X Y : Defs.Paths.Start N)
    (hX : X ∉ Defs.Paths.containerAllowed N L a U) :
    Defs.Paths.euclideanBridge N β X Y (Defs.Paths.containerSurvives N L a U) = 0 := by
  unfold Defs.Paths.euclideanBridge
  apply measure_eq_zero_iff_ae_notMem.mpr
  have ha := Measure.ae_smul_measure
    (Defs.Paths.OAIBridge.euclidean_endpoint N β X Y).2
    (Defs.Paths.endpointWeight N β X Y)
  filter_upwards [ha] with x hx
  intro hs
  exact hX (by simpa only [hx.1] using hs Defs.Paths.zeroTime)

theorem ContainerLoopDisintegrationStatementV2_holds :
    SFLean.Full.Operators.Fix.ContainerLoopDisintegrationStatementV2 := by
  intro N _ U a T hopen _ _ _
  let β := duration T
  let A := Defs.Paths.containerAllowed N unitLength a U
  let S := Defs.Paths.containerSurvives N unitLength a U
  let f (π : Equiv.Perm (Fin N)) (X : Defs.Paths.Start N) :=
    Defs.Paths.euclideanBridge N β X (fun i => X (π i)) S
  have hs : MeasurableSet S :=
    (PATH013.DomainMeasurableStatement_holds.2 N unitLength a U hopen).2.measurableSet
  have hm (π : Equiv.Perm (Fin N)) : Measurable (f π) :=
    PATH005.measurable_survival_integrand N β π S hs
  have hfull (π : Equiv.Perm (Fin N)) :
      (∫⁻ X in A, f π X ∂Defs.Paths.configurationLebesgue N) =
        ∫⁻ X, f π X ∂Defs.Paths.configurationLebesgue N := by
    apply setLIntegral_eq_of_support_subset
    intro X hX
    by_contra hnot
    exact hX (containerBridge_zero_outside N unitLength a U β X _ hnot)
  have hsum : Measurable (fun X => ∑ π : Equiv.Perm (Fin N), f π X) :=
    Finset.measurable_sum _ (fun π _ => hm π)
  change Defs.Paths.containerPartition N unitLength a U β = _
  rw [PATH005.container_partition_eq N unitLength a U β hs]
  change (N.factorial : ℝ≥0∞)⁻¹ *
    ∑ π : Equiv.Perm (Fin N), (∫⁻ X in A, f π X ∂Defs.Paths.configurationLebesgue N) = _
  simp_rw [hfull]
  rw [← lintegral_finsetSum _ (fun π _ => hm π), ← lintegral_const_mul _ hsum]
  exact ((configurationStart_preserving N).lintegral_comp (measurable_const.mul hsum)).symm

end SFLean.Full.W.FOX006
