module

public import SFLean.W.AFD29.EntropyTools

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal

namespace SFLean.Full.W.DEDUP18
open SFLean.Full.Entropy

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {I K : Type*}

theorem isometricImage_compress (V : E →ₗᵢ[ℂ] F) (T : E →L[ℂ] E) :
    V.toContinuousLinearMap.adjoint ∘L isometricImage V T ∘L V.toContinuousLinearMap = T := by
  simp only [isometricImage, ← ContinuousLinearMap.comp_assoc, V.adjoint_comp_self,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  rw [ContinuousLinearMap.comp_assoc, V.adjoint_comp_self]
  rfl

/-- Density is recovered from an isometric image, including unused coordinates. -/
theorem isometryDensity_reflect (a : HilbertBasis I ℂ E) (b : HilbertBasis K ℂ F)
    (V : E →ₗᵢ[ℂ] F) (T : E →L[ℂ] E) (h : Density b (isometricImage V T)) :
    Density a T := by
  have hp : T.IsPositive := by
    have hc := h.1.adjoint_conj V.toContinuousLinearMap
    rwa [isometricImage_compress] at hc
  have hn (i : I) : 0 ≤ diagonal a T i := hp.re_inner_nonneg_right _
  have hm (i : K) : 0 ≤ diagonal b (isometricImage V T) i := h.1.re_inner_nonneg_right _
  have ht : positiveTrace a T = ENNReal.ofReal 1 := by
    rw [← ENW012.positiveTrace_isometricImage a b V T hp, positiveTrace,
      ← ENNReal.ofReal_tsum_of_nonneg hm h.2.summable, h.2.tsum_eq]
  have hf : (∑' i, ENNReal.ofReal (diagonal a T i)) ≠ ⊤ := by
    rw [← positiveTrace, ht]
    exact ENNReal.ofReal_ne_top
  have he : (∑' i, diagonal a T i) = 1 := by
    rw [← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 from zero_le_one), ← ht,
      positiveTrace, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hn _)]
  refine ⟨hp, ?_⟩
  have hs := ENNReal.hasSum_toReal hf
  simpa only [ENNReal.toReal_ofReal (hn _), he] using hs

end SFLean.Full.W.DEDUP18
