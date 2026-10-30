module

public import SFLean.Full.Contrib.RESID330.SpectralNodes
public import SFLean.W.THX002.KernelPair

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID330
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID330

theorem integrable_series {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℂ} (hi : ∀ k, Integrable (F k) μ)
    (hs : Summable (fun k => ∫ x, ‖F k x‖ ∂μ)) :
    Integrable (fun x => ∑' k, F k x) μ := by
  refine ⟨AEStronglyMeasurable.tsum (fun k => (hi k).aestronglyMeasurable), ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    (∫⁻ x, ‖∑' k, F k x‖ₑ ∂μ) ≤ ∫⁻ x, ∑' k, ‖F k x‖ₑ ∂μ :=
      lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)
    _ = ∑' k, ∫⁻ x, ‖F k x‖ₑ ∂μ :=
      lintegral_tsum (fun k => (hi k).aestronglyMeasurable.enorm)
    _ = ∑' k, ENNReal.ofReal (∫ x, ‖F k x‖ ∂μ) := by
      apply tsum_congr
      intro k
      exact (ofReal_integral_norm_eq_lintegral_enorm (hi k)).symm
    _ < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg (fun _ => norm_nonneg _)) hs]
      exact ENNReal.ofReal_lt_top

theorem summable_pairTerm_norm_integral {g : Geometry} {j : ℕ} {σ : State g j}
    (hn : ∀ k, 0 ≤ σ.weight k) (hs : Summable σ.weight)
    (hv : ∀ k, ‖(σ.vector k).1‖ = 1) (u w : Scalar g j) :
    Summable (fun k => ∫ Z, ‖THX002.kernelPairTerm σ u w k Z‖
      ∂(configLaw g j).prod (configLaw g j)) := by
  apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _))
    (f := fun k => σ.weight k * ((‖u‖ ^ 2 + 1) / 2) * ((1 + ‖w‖ ^ 2) / 2))
  · intro k
    rw [THX002.kernelPairTerm_norm_integral, abs_of_nonneg (hn k)]
    have hA := THX002.scalar_inner_norm_integral_le u (σ.vector k).1
    have hB := THX002.scalar_inner_norm_integral_le (σ.vector k).1 w
    rw [hv k, one_pow] at hA hB
    have hh := mul_le_mul hA hB (integral_nonneg (fun _ => norm_nonneg _)) (by positivity)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (hn k)
  · exact (hs.mul_right _).mul_right _

theorem summable_weight_kernel_pairing {g : Geometry} {j : ℕ} {σ : State g j}
    (hn : ∀ k, 0 ≤ σ.weight k) (hs : Summable σ.weight)
    (hv : ∀ k, ‖(σ.vector k).1‖ = 1) (u w : Scalar g j) :
    Integrable (fun Z : Config j × Config j =>
      star (u Z.1) * stateKernel σ Z.1 Z.2 * w Z.2)
      ((configLaw g j).prod (configLaw g j)) ∧
    (∫ Z : Config j × Config j,
      star (u Z.1) * stateKernel σ Z.1 Z.2 * w Z.2
      ∂(configLaw g j).prod (configLaw g j)) = statePair σ u w := by
  have hsum := summable_pairTerm_norm_integral hn hs hv u w
  have hi := integrable_series (THX002.kernelPairTerm_integrable σ u w) hsum
  refine ⟨?_, ?_⟩
  · simpa only [THX002.kernelPairTerm_tsum] using hi
  · have he := (hasSum_integral_of_summable_integral_norm
      (THX002.kernelPairTerm_integrable σ u w) hsum).tsum_eq
    simpa only [THX002.kernelPairTerm_integral, THX002.kernelPairTerm_tsum, statePair]
      using he.symm

theorem spectralHeatKernel_measurable {g : Geometry} {j : ℕ}
    (a : ℕ → ℝ) (v : ℕ → Jet g j) (t : ℝ) :
    Measurable (Function.uncurry (spectralHeatKernel a v t)) :=
  THX002.stateKernel_measurable (heatFamily a v t)

theorem spectralHeatKernel_star {g : Geometry} {j : ℕ}
    (a : ℕ → ℝ) (v : ℕ → Jet g j) (t : ℝ) (X Y : Config j) :
    star (spectralHeatKernel a v t X Y) = spectralHeatKernel a v t Y X := by
  simp only [spectralHeatKernel, stateKernel, tsum_star, star_mul, star_star,
    heatFamily, show ∀ x : ℝ, star (x : ℂ) = (x : ℂ) from fun x => Complex.conj_ofReal x]
  apply tsum_congr
  intro k
  ring

theorem spectralHeatKernel_pairing {g : Geometry} {j : ℕ}
    (a : ℕ → ℝ) (v : ℕ → Jet g j)
    (hv : Orthonormal ℂ (fun k => (v k).1))
    (t : ℝ) (hs : Summable (fun k => Real.exp (-t * a k))) (u w : Scalar g j) :
    Integrable (fun Z : Config j × Config j =>
      star (u Z.1) * spectralHeatKernel a v t Z.1 Z.2 * w Z.2)
      ((configLaw g j).prod (configLaw g j)) ∧
    (∫ Z : Config j × Config j,
      star (u Z.1) * spectralHeatKernel a v t Z.1 Z.2 * w Z.2
      ∂(configLaw g j).prod (configLaw g j)) =
        ∑' k, (Real.exp (-t * a k) : ℂ) * inner ℂ u (v k).1 * inner ℂ (v k).1 w := by
  exact summable_weight_kernel_pairing
    (σ := heatFamily a v t) (fun _ => Real.exp_nonneg _) hs hv.norm_eq_one u w

end SFLean.Full.W.RESID330
