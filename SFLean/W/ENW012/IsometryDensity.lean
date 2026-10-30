module

public import SFLean.Full.Entropy.Isometry

@[expose] public section

namespace SFLean.Full.W.ENW012

noncomputable section
open scoped BigOperators ENNReal
open SFLean.Full.Entropy

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {I J : Type*}

/-- Parseval identifies the two squared-norm sums of a map and its adjoint. -/
theorem sum_norm_sq_adjoint (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ F)
    (A : E →L[ℂ] F) :
    (∑' j, ENNReal.ofReal (‖A.adjoint (b j)‖ ^ 2)) =
      ∑' i, ENNReal.ofReal (‖A (a i)‖ ^ 2) := by
  calc
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (a i) (A.adjoint (b j))‖ ^ 2) := by
      simp only [Vendor.QuantumTrace.basis_tsum_enorm_sq]
    _ = ∑' i, ∑' j, ENNReal.ofReal (‖inner ℂ (a i) (A.adjoint (b j))‖ ^ 2) :=
      ENNReal.tsum_comm
    _ = ∑' i, ∑' j, ENNReal.ofReal (‖inner ℂ (b j) (A (a i))‖ ^ 2) := by
      simp only [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
    _ = _ := by simp only [Vendor.QuantumTrace.basis_tsum_enorm_sq]

/-- The extended positive trace is preserved by an isometric embedding. -/
theorem positiveTrace_isometricImage (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ F)
    (V : E →ₗᵢ[ℂ] F) (T : E →L[ℂ] E) (hT : T.IsPositive) :
    positiveTrace b (isometricImage V T) = positiveTrace a T := by
  let S := CFC.sqrt T
  have hs : S.IsSymmetric :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSymmetric
  have hdiag (x : F) :
      (inner ℂ x (isometricImage V T x)).re = ‖S (V.toContinuousLinearMap.adjoint x)‖ ^ 2 := by
    change (inner ℂ x (V.toContinuousLinearMap (T (V.toContinuousLinearMap.adjoint x)))).re = _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact Vendor.QuantumTrace.sqrt_inner_eq hT _
  calc
    _ = ∑' j, ENNReal.ofReal (‖S (V.toContinuousLinearMap.adjoint (b j))‖ ^ 2) := by
      simp only [positiveTrace, diagonal, hdiag]
    _ = ∑' i, ENNReal.ofReal (‖V.toContinuousLinearMap (S (a i))‖ ^ 2) := by
      simpa only [ContinuousLinearMap.adjoint_comp, hs.clm_adjoint_eq,
        ContinuousLinearMap.comp_apply] using sum_norm_sq_adjoint a b (V.toContinuousLinearMap ∘L S)
    _ = _ := by
      simp only [positiveTrace, diagonal, Vendor.QuantumTrace.sqrt_inner_eq hT,
        LinearIsometry.coe_toContinuousLinearMap, V.norm_map, S]

/-- Isometric embeddings preserve positive density operators. -/
theorem IsometryDensityStatement_holds (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ F) :
    SFLean.Full.Entropy.IsometryDensityStatement a b := by
  intro V T hT
  have hp : (isometricImage V T).IsPositive := hT.1.conj_adjoint V.toContinuousLinearMap
  refine ⟨hp, ?_⟩
  have hn (i : I) : 0 ≤ diagonal a T i := hT.1.re_inner_nonneg_right _
  have hm (j : J) : 0 ≤ diagonal b (isometricImage V T) j := hp.re_inner_nonneg_right _
  have ht : positiveTrace b (isometricImage V T) = ENNReal.ofReal 1 := by
    rw [positiveTrace_isometricImage a b V T hT.1, positiveTrace,
      ← ENNReal.ofReal_tsum_of_nonneg hn hT.2.summable, hT.2.tsum_eq]
  have hf : (∑' j, ENNReal.ofReal (diagonal b (isometricImage V T) j)) ≠ ⊤ := by
    rw [← positiveTrace, ht]
    exact ENNReal.ofReal_ne_top
  have he : (∑' j, diagonal b (isometricImage V T) j) = 1 := by
    rw [← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 from zero_le_one), ← ht,
      positiveTrace, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hm _)]
  have hh := ENNReal.hasSum_toReal hf
  simpa only [ENNReal.toReal_ofReal (hm _), he] using hh

end
end SFLean.Full.W.ENW012
