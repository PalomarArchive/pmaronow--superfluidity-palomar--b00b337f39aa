module

public import SFLean.Full.Contrib.CMM.Container
public import SFLean.W.DEDUP201.Transport
public import SFLean.W.FOX006.ContainerMass

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM01
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

theorem allowed_container (N : ℕ) (L : Length) (r : ℝ) (Ω : Set R3) :
    SFLean.Full.Thermal.Slab.allowed (.container (dilatedContainer Ω L)) N r =
      containerAllowed N L r Ω := by
  rfl

theorem survival_container (N : ℕ) (L : Length) (r : ℝ) (Ω : Set R3) :
    survival (.container (dilatedContainer Ω L)) N r = containerSurvives N L r Ω := by
  rfl

theorem symmetric_container (N : ℕ) (L : Length) (r u : ℝ) (Ω : Set R3)
    (X Y : Start N) :
    symmetricKernel (.container (dilatedContainer Ω L)) N r u X Y =
      SFLean.Full.Challenge.V2.Stiffness.containerSymmetricKernel N L r Ω (duration u) X Y := by
  rfl

theorem partitionAt_container (N : ℕ) (L : Length) (r u : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) :
    partitionAt (.container (dilatedContainer Ω L)) N r u =
      SFLean.Full.Defs.Paths.containerPartition N L r Ω (duration u) := by
  classical
  let A := containerAllowed N L r Ω
  let S := containerSurvives N L r Ω
  let f (π : Equiv.Perm (Fin N)) (X : Start N) :=
    euclideanBridge N (duration u) X (fun i => X (π i)) S
  have hS : MeasurableSet S := SLW028.measurableSet_containerSurvives N L r Ω hΩ
  have hf (π : Equiv.Perm (Fin N)) : Measurable (f π) :=
    PATH005.measurable_survival_integrand N (duration u) π S hS
  have hfull (π : Equiv.Perm (Fin N)) :
      (∫⁻ X in A, f π X ∂configurationLebesgue N) =
        ∫⁻ X, f π X ∂configurationLebesgue N := by
    apply setLIntegral_eq_of_support_subset
    intro X hX
    by_contra hnot
    exact hX (FOX006.containerBridge_zero_outside N L r Ω (duration u) X _ hnot)
  unfold partitionAt
  change (∫⁻ X, (N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin N), f π X
    ∂configurationLebesgue N) = _
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun π _ => hf π),
    lintegral_finsetSum _ (fun π _ => hf π),
    PATH005.container_partition_eq N L r Ω (duration u) hS]
  simp_rw [← hfull]
  rfl

theorem duration_val (u : Duration) : duration u.val = u := by
  apply Subtype.ext
  simp [duration, u.property]

end SFLean.Full.W.CMM01
