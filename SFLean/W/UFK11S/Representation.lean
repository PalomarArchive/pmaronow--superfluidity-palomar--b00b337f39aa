module

public import SFLean.W.UFK11S.KernelForm

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK11S

open SFLean.Full.Contrib.BHYP

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-- Absolute pairings on a closed carrier suffice for bounded representation.
Finite-measure restrictions and two applications of uniform boundedness give
the bound without a separate quantitative estimate for the full kernel. -/
theorem exists_kernel_form (S : Submodule ℂ (Lp ℂ 2 μ)) [CompleteSpace S]
    (k : X → X → ℂ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x y, ‖k x y‖ ≤ C)
    (hi : ∀ f g : S, Integrable (kernelPair μ k f g) (μ.prod μ)) :
    ∃ B : S →L⋆[ℂ] S →L[ℂ] ℂ, ∀ g f : S,
      B g f = ∫ z, kernelPair μ k f g z ∂(μ.prod μ) := by
  classical
  choose B hB using fun n => exists_truncated_form S k C hC hb hi
    (spanningSets μ n) (measurableSet_spanningSets μ n)
    (measure_spanningSets_lt_top μ n).ne
  let F := kernelFormLinear S k (μ.prod μ) le_rfl hi
  have hUnion : (⋃ n : ℕ, spanningSets μ n ×ˢ spanningSets μ n) = univ := by
    ext z
    simp only [mem_iUnion, mem_prod, mem_univ, iff_true]
    exact ((eventually_mem_spanningSets μ z.1).and
      (eventually_mem_spanningSets μ z.2)).exists
  have hlim (g f : S) : Tendsto (fun n => B n g f) atTop (𝓝 (F g f)) := by
    change Tendsto _ atTop (𝓝 (∫ z, kernelPair μ k f g z ∂(μ.prod μ)))
    simp_rw [hB, Measure.prod_restrict]
    have hl := tendsto_setIntegral_of_monotone
      (fun n => (measurableSet_spanningSets μ n).prod (measurableSet_spanningSets μ n))
      (fun i j hij => Set.prod_mono (monotone_spanningSets μ hij)
        (monotone_spanningSets μ hij)) (hi f g).integrableOn
    simpa only [hUnion, Measure.restrict_univ] using hl
  have hpoint : ∀ g : S, ∃ Cg : ℝ, ∀ n, ‖B n g‖ ≤ Cg := by
    intro g
    apply banach_steinhaus
    intro f
    obtain ⟨Cg, hCg⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto (fun n => B n g f) (hlim g f))
    exact ⟨Cg, fun n => hCg _ ⟨n, rfl⟩⟩
  obtain ⟨A, hA⟩ := banach_steinhaus (𝕜 := ℂ) (𝕜₂ := ℂ) (E := S)
    (F := S →L[ℂ] ℂ) (σ₁₂ := starRingEnd ℂ) (g := B) hpoint
  refine ⟨F.mkContinuous₂ A ?_, fun _ _ => rfl⟩
  intro g f
  apply le_of_tendsto (hlim g f).norm
  exact Eventually.of_forall fun n => ((B n).le_opNorm₂ g f).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hA n) (norm_nonneg g)) (norm_nonneg f))

theorem exists_kernel_operator (S : Submodule ℂ (Lp ℂ 2 μ)) [CompleteSpace S]
    (k : X → X → ℂ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x y, ‖k x y‖ ≤ C)
    (hi : ∀ f g : S, Integrable (kernelPair μ k f g) (μ.prod μ)) :
    ∃ T : S →L[ℂ] S, ∀ f g : S,
      inner ℂ g (T f) = ∫ z, kernelPair μ k f g z ∂(μ.prod μ) := by
  obtain ⟨B, hB⟩ := exists_kernel_form S k C hC hb hi
  refine ⟨(InnerProductSpace.continuousLinearMapOfBilin B).adjoint, ?_⟩
  intro f g
  rw [ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  exact hB g f

end SFLean.Full.W.UFK11S
