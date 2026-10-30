module

public import SFLean.W.SLW041.Trace
public import SFLean.W.SLW041.ContainerKernel
public import SFLean.W.PATH024.Split
public import SFLean.W.PATH012.Kernel
public import SFLean.W.PATH011.KilledSymmetry

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW041
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] euclideanBridge torusBridge kernelMass

theorem container_permuted_kernel_split (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (x₀ : R3) (hΩ : IsOpen Ω) (s t : Duration) (X Z : Start N)
    (π σ : Equiv.Perm (Fin N)) :
    (∫⁻ Y, euclideanBridge N s X (fun i => Y (π i)) (containerSurvives N L a Ω) *
      euclideanBridge N t Y (fun i => Z (σ i)) (containerSurvives N L a Ω)
      ∂cutMeasure (containerGas N L a Ω x₀)) =
      euclideanBridge N (addDuration s t) X (fun i => Z (σ (π i)))
        (containerSurvives N L a Ω) := by
  simp_rw [container_killed_permute_first N L a Ω hΩ s X _ π]
  rw [container_killed_split_restrict N L a Ω x₀ hΩ]
  exact (container_killed_permute_first N L a Ω hΩ (addDuration s t) X
    (fun i => Z (σ i)) π).symm

theorem container_kernel_composition (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (x₀ : R3) (hΩ : IsOpen Ω) (s t : Duration) (X Z : Start N) :
    (∫⁻ Y, kernelMass (containerGas N L a Ω x₀) s (X,Y) *
      kernelMass (containerGas N L a Ω x₀) t (Y,Z)
      ∂cutMeasure (containerGas N L a Ω x₀)) =
      kernelMass (containerGas N L a Ω x₀) (addDuration s t) (X,Z) := by
  classical
  let c : ℝ≥0∞ := (N.factorial : ℝ≥0∞)⁻¹
  let F (π σ : Equiv.Perm (Fin N)) (Y : Start N) :=
    euclideanBridge N s X (fun i => Y (π i)) (containerSurvives N L a Ω) *
      euclideanBridge N t Y (fun i => Z (σ i)) (containerSurvives N L a Ω)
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
        kernelMass (containerGas N L a Ω x₀) t (Y,Z) =
        c * c * ∑ π, ∑ σ, F π σ Y := by
    rw [kernelMass_eq, kernelMass_eq]
    change (c * ∑ π : Equiv.Perm (Fin N),
      euclideanBridge N s X (fun i => Y (π i)) (containerSurvives N L a Ω)) *
      (c * ∑ σ : Equiv.Perm (Fin N),
        euclideanBridge N t Y (fun i => Z (σ i)) (containerSurvives N L a Ω)) = _
    rw [mul_mul_mul_comm, Finset.sum_mul]
    simp only [Finset.mul_sum, F]
  rw [show (fun Y => kernelMass (containerGas N L a Ω x₀) s (X,Y) *
    kernelMass (containerGas N L a Ω x₀) t (Y,Z)) =
      (fun Y => c * c * ∑ π, ∑ σ, F π σ Y) from funext hexpand]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun π _ =>
    Finset.measurable_sum _ fun σ _ => hm π σ)]
  rw [lintegral_finsetSum _ (fun π _ => Finset.measurable_sum _ fun σ _ => hm π σ)]
  simp_rw [lintegral_finsetSum _ (fun σ _ => hm _ σ)]
  have hp (π : Equiv.Perm (Fin N)) :
      (∑ σ, ∫⁻ Y, F π σ Y ∂cutMeasure (containerGas N L a Ω x₀)) =
        ∑ σ : Equiv.Perm (Fin N), euclideanBridge N (addDuration s t) X
          (fun i => Z (σ i)) (containerSurvives N L a Ω) := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin N), euclideanBridge N (addDuration s t) X
          (fun i => Z ((σ * π) i)) (containerSurvives N L a Ω) := by
        apply Finset.sum_congr rfl
        intro σ _
        exact container_permuted_kernel_split N L a Ω x₀ hΩ s t X Z π σ
      _ = _ := Equiv.sum_comp (Equiv.mulRight π)
        (fun σ => euclideanBridge N (addDuration s t) X
          (fun i => Z (σ i)) (containerSurvives N L a Ω))
  simp_rw [hp]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_perm, Fintype.card_fin]
  rw [kernelMass_eq]
  change c * c * ((N.factorial : ℝ≥0∞) * _) = c * _
  rw [mul_assoc c c, ← mul_assoc c (N.factorial : ℝ≥0∞),
    ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero N)
      (by simp), one_mul]
  rfl

theorem torus_kernel_composition (N : ℕ) (L : Length) (a : ℝ) (s t : Duration)
    (X Z : Configuration N L) (hX : X ∈ allowed N L a) (hZ : Z ∈ allowed N L a) :
    (∫⁻ Y, kernelMass (torusGas N L a) s (X,Y) * kernelMass (torusGas N L a) t (Y,Z)
      ∂cutMeasure (torusGas N L a)) = kernelMass (torusGas N L a) (addDuration s t) (X,Z) := by
  simp_rw [torus_kernelMass_eq]
  exact SFLean.Full.W.PATH024.SymmetrizedKernelSplitStatement_holds
    SFLean.Full.W.PATH024.measurable_euclideanBridge
    SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds
    (fun N s t X Z => SFLean.Full.W.PATH018.euclidean_split N s t X Z)
    SFLean.Full.W.PATH012.TorusKilledSplitStatement_holds
    SFLean.Full.W.PATH011.TorusKilledSymmetryStatement_holds N L a s t X Z hX hZ

theorem KernelCompositionStatement_holds : SFLean.Full.Slabs.KernelCompositionStatement := by
  constructor
  · intro N L a _ s t X Z hX hZ
    exact torus_kernel_composition N L a s t X Z hX hZ
  · intro N L a Ω x₀ hs s t X Z _ _
    exact container_kernel_composition N L a Ω x₀ hs.2.2.1 s t X Z

end SFLean.Full.W.SLW041
