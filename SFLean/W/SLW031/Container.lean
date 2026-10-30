module

public import SFLean.W.SLW031.ContainerKernel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW031
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] euclideanBridge

theorem container_permuted_split (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s t : Duration) (X Z : Start N) (π σ : Equiv.Perm (Fin N)) :
    (∫⁻ Y in containerAllowed N L a Ω,
      euclideanBridge N s X (fun i => Y (π i)) (containerSurvives N L a Ω) *
        euclideanBridge N t Y (fun i => Z (σ i)) (containerSurvives N L a Ω)
          ∂configurationLebesgue N) =
      euclideanBridge N (addDuration s t) X (fun i => Z (σ (π i)))
        (containerSurvives N L a Ω) := by
  simp_rw [container_permute_first N L a Ω hΩ s π X]
  rw [container_killed_split N L a Ω hΩ s t]
  exact (container_permute_first N L a Ω hΩ (addDuration s t) π X
    (fun i => Z (σ i))).symm

theorem container_composition (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (x₀ : R3)
    (hΩ : IsOpen Ω) (s t : Duration) (X Z : Start N) :
    (∫⁻ Y, kernelMass (containerGas N L a Ω x₀) s (X,Y) *
      kernelMass (containerGas N L a Ω x₀) t (Y,Z) ∂cutMeasure (containerGas N L a Ω x₀)) =
        kernelMass (containerGas N L a Ω x₀) (addDuration s t) (X,Z) := by
  let c : ℝ≥0∞ := (N.factorial : ℝ≥0∞)⁻¹
  let K (r : Duration) (U V : Start N) :=
    euclideanBridge N r U V (containerSurvives N L a Ω)
  let F (π σ : Equiv.Perm (Fin N)) (Y : Start N) :=
    K s X (fun i => Y (π i)) * K t Y (fun i => Z (σ i))
  have hs := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet
  have hm (π σ : Equiv.Perm (Fin N)) : Measurable (F π σ) := by
    have hleft : Measurable (fun Y : Start N => (X, fun i => Y (π i))) := by fun_prop
    have hright : Measurable (fun Y : Start N => (Y, fun i => Z (σ i))) := by fun_prop
    exact (((Measure.measurable_coe hs).comp
      (SFLean.Full.W.PATH024.measurable_euclideanBridge N s)).comp hleft).mul
        (((Measure.measurable_coe hs).comp
          (SFLean.Full.W.PATH024.measurable_euclideanBridge N t)).comp hright)
  have hexpand (Y : Start N) :
      kernelMass (containerGas N L a Ω x₀) s (X,Y) *
        kernelMass (containerGas N L a Ω x₀) t (Y,Z) = c * c * ∑ π, ∑ σ, F π σ Y := by
    rw [kernelMass_eq, kernelMass_eq]
    change (c * ∑ π : Equiv.Perm (Fin N), K s X (fun i => Y (π i))) *
      (c * ∑ σ : Equiv.Perm (Fin N), K t Y (fun i => Z (σ i))) = _
    rw [mul_mul_mul_comm, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rfl
  rw [show (fun Y => kernelMass (containerGas N L a Ω x₀) s (X,Y) *
    kernelMass (containerGas N L a Ω x₀) t (Y,Z)) =
      (fun Y => c * c * ∑ π, ∑ σ, F π σ Y) from funext hexpand]
  change (∫⁻ Y in containerAllowed N L a Ω, c * c * ∑ π, ∑ σ, F π σ Y
    ∂configurationLebesgue N) = _
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun π _ =>
    Finset.measurable_sum _ fun σ _ => hm π σ),
    lintegral_finsetSum _ (fun π _ => Finset.measurable_sum _ fun σ _ => hm π σ)]
  simp_rw [lintegral_finsetSum _ (fun σ _ => hm _ σ)]
  have hp (π : Equiv.Perm (Fin N)) :
      (∑ σ, ∫⁻ Y in containerAllowed N L a Ω, F π σ Y ∂configurationLebesgue N) =
        ∑ σ : Equiv.Perm (Fin N), K (addDuration s t) X (fun i => Z (σ i)) := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin N), K (addDuration s t) X (fun i => Z ((σ * π) i)) := by
        apply Finset.sum_congr rfl
        intro σ _
        exact container_permuted_split N L a Ω hΩ s t X Z π σ
      _ = _ := Equiv.sum_comp (Equiv.mulRight π)
        (fun σ => K (addDuration s t) X (fun i => Z (σ i)))
  simp_rw [hp]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_perm, Fintype.card_fin]
  rw [kernelMass_eq]
  change c * c * ((N.factorial : ℝ≥0∞) * _) = c * _
  rw [mul_assoc c c, ← mul_assoc c (N.factorial : ℝ≥0∞),
    ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero N) (by simp), one_mul]
  rfl

theorem container_trace (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (x₀ : R3)
    (hΩ : IsOpen Ω) (s : Duration) :
    (∫⁻ Y, kernelMass (containerGas N L a Ω x₀) s (Y,Y)
      ∂cutMeasure (containerGas N L a Ω x₀)) = (containerGas N L a Ω x₀).Z s := by
  have hs := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet
  simp_rw [kernelMass_eq]
  change (∫⁻ Y in containerAllowed N L a Ω, (N.factorial : ℝ≥0∞)⁻¹ *
    ∑ π : Equiv.Perm (Fin N), euclideanBridge N s Y (fun i => Y (π i))
      (containerSurvives N L a Ω) ∂configurationLebesgue N) = containerPartition N L a Ω s
  rw [SFLean.Full.W.PATH005.container_partition_eq N L a Ω s hs,
    lintegral_const_mul _ (Finset.measurable_sum _ fun π _ =>
      SFLean.Full.W.PATH005.measurable_survival_integrand N s π _ hs),
    lintegral_finsetSum _ (fun π _ =>
      SFLean.Full.W.PATH005.measurable_survival_integrand N s π _ hs)]

end SFLean.Full.W.SLW031
