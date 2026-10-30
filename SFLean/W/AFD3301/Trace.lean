module

public import SFLean.W.THX006.Covariance
public import SFLean.W.THX002.KernelPair
public import SFLean.W.THW023.StateLaw
public import SFLean.W.THW071.ColorFactors
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD3301
open SFLean.Full.Thermal.Energy

theorem compressed_mass_eq {Ω Δ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {μ : Measure Ω} {ν : Measure Δ} {v : Ω → H} {w : Δ → H}
    (hv : AEStronglyMeasurable v μ) (hw : AEStronglyMeasurable w ν)
    (hv₂ : Integrable (fun z => ‖v z‖ ^ 2) μ)
    (hw₂ : Integrable (fun z => ‖w z‖ ^ 2) ν)
    (he : ∀ u, (∫ z, ‖inner ℂ u (v z)‖ ^ 2 ∂μ) =
      ∫ z, ‖inner ℂ u (w z)‖ ^ 2 ∂ν) (A : H →L[ℂ] H) :
    (∫ z, ‖A (v z)‖ ^ 2 ∂μ) = ∫ z, ‖A (w z)‖ ^ 2 ∂ν := by
  let b := OAI.HardSphere.Density.basis H
  have := THX006.hilbertBasis_index_countable b
  have hvA := A.comp_memLp' ((memLp_two_iff_integrable_sq_norm hv).mpr hv₂)
  have hwA := A.comp_memLp' ((memLp_two_iff_integrable_sq_norm hw).mpr hw₂)
  have hiA := (memLp_two_iff_integrable_sq_norm hvA.aestronglyMeasurable).mp hvA
  have hjA := (memLp_two_iff_integrable_sq_norm hwA.aestronglyMeasurable).mp hwA
  dsimp only [Function.comp_def] at hvA hwA hiA hjA
  have hs := THX006.covariance_trace b hvA.aestronglyMeasurable hiA
  have ht := THX006.covariance_trace b hwA.aestronglyMeasurable hjA
  have heq (i) :
      (inner ℂ (b i) (THX006.covariance μ (fun z => A (v z)) (b i))).re =
        (inner ℂ (b i) (THX006.covariance ν (fun z => A (w z)) (b i))).re := by
    rw [THX006.covariance_diagonal hvA.aestronglyMeasurable hiA,
      THX006.covariance_diagonal hwA.aestronglyMeasurable hjA]
    simp only [Complex.ofReal_re, ← ContinuousLinearMap.adjoint_inner_left]
    exact he (A.adjoint (b i))
  exact (hs.congr_fun (fun i => (heq i).symm)).unique ht

theorem scalar_inner_norm_integral_le_mul {g : Geometry} {j : ℕ}
    (u v : Scalar g j) :
    (∫ X, ‖u X‖ * ‖v X‖ ∂configLaw g j) ≤ ‖u‖ * ‖v‖ := by
  have h := integral_mul_norm_le_Lp_mul_Lq
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.HolderConjugate 2 2)
    (show MemLp u (ENNReal.ofReal 2) (configLaw g j) by simpa using Lp.memLp u)
    (show MemLp v (ENNReal.ofReal 2) (configLaw g j) by simpa using Lp.memLp v)
  simpa only [Real.rpow_two, THW025.scalar_norm_sq_integral,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)] using h

end SFLean.Full.W.AFD3301
