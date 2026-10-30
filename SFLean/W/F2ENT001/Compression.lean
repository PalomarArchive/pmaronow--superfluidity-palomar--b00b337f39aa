module

public import SFLean.Full.Fix2.ENT.Approximation
public import SFLean.Full.Entropy.Vendor.TraceBasics

@[expose] public section

namespace SFLean.Full.W.F2ENT001
noncomputable section
open SFLean.Full.Entropy
open scoped BigOperators ComplexOrder MatrixOrder

variable {X d : Type*} [Fintype d]

/-- Projection onto a finite orthonormal family, with zero slots allowed. -/
def frameProjection (v : d → Hilbert X) : Operator X :=
  ∑ i, InnerProductSpace.rankOne ℂ (v i) (v i)

theorem frameProjection_apply (v : d → Hilbert X) (x : Hilbert X) :
    frameProjection v x = ∑ i, inner ℂ (v i) x • v i := by
  simp [frameProjection]

theorem frameProjection_adjoint (v : d → Hilbert X) :
    (frameProjection v).adjoint = frameProjection v := by
  simp [frameProjection]

theorem frameProjection_apply_frame (v : d → Hilbert X)
    (hv : Entropy.Fix.PaddedFrame v) (j : d) : frameProjection v (v j) = v j := by
  classical
  simp only [frameProjection, _root_.sum_apply, InnerProductSpace.rankOne_apply]
  rw [Finset.sum_eq_single j]
  · rcases hv.1 j with hj | hj
    · simp [hj]
    · simp [inner_self_eq_norm_sq_to_K, hj]
  · intro i _ hij
    rw [hv.2 i j hij, zero_smul]
  · simp

theorem frameProjection_norm_le (v : d → Hilbert X)
    (hv : Entropy.Fix.PaddedFrame v) : ‖frameProjection v‖ ≤ 1 := by
  apply IsStarProjection.norm_le
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    change frameProjection v (frameProjection v x) = frameProjection v x
    rw [frameProjection_apply v x, map_sum]
    simp only [map_smul, frameProjection_apply_frame v hv]
  · exact frameProjection_adjoint v

theorem embed_gram (v : d → Hilbert X) (T : Operator X) :
    embedMatrix v (fun i j => inner ℂ (v i) (T (v j))) =
      frameProjection v * T * (frameProjection v).adjoint := by
  rw [frameProjection_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  simp only [embedMatrix, frameProjection, _root_.sum_apply,
    _root_.smul_apply, InnerProductSpace.rankOne_apply,
    mul_apply_eq_comp, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem embed_positive (v : d → Hilbert X) (M : Matrix d d ℂ)
    (hM : M.PosSemidef) : (embedMatrix v M).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have h := hM.dotProduct_mulVec_nonneg (fun i => inner ℂ (v i) x)
  have he : inner ℂ x (embedMatrix v M x) =
      star (fun i => inner ℂ (v i) x) ⬝ᵥ M.mulVec (fun i => inner ℂ (v i) x) := by
    simp only [embedMatrix, _root_.sum_apply, _root_.smul_apply,
      inner_sum, inner_smul_right, InnerProductSpace.rankOne_apply, Matrix.mulVec,
      dotProduct, Pi.star_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show star (inner ℂ (v i) x) = inner ℂ x (v i) from inner_conj_symm _ _]
    ring
  have hx : 0 ≤ inner ℂ (embedMatrix v M x) x := by
    rw [← inner_conj_symm, he]
    apply Complex.nonneg_iff.mpr
    exact ⟨(Complex.nonneg_iff.mp h).1,
      by simp only [Complex.conj_im, ← (Complex.nonneg_iff.mp h).2, neg_zero]⟩
  exact ⟨by apply Complex.ext <;> simp [(Complex.nonneg_iff.mp hx).2],
    (Complex.nonneg_iff.mp hx).1⟩

theorem embed_mono (v : d → Hilbert X) {M N : Matrix d d ℂ} (h : M ≤ N) :
    embedMatrix v M ≤ embedMatrix v N := by
  rw [ContinuousLinearMap.le_def]
  have he : embedMatrix v N - embedMatrix v M = embedMatrix v (N - M) := by
    simp [embedMatrix, sub_smul, Finset.sum_sub_distrib]
  rw [he]
  exact embed_positive v _ h

theorem positive_inner_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (hT : T.IsPositive) (x y : E) :
    ‖inner ℂ x (T y)‖ ≤ ((inner ℂ x (T x)).re + (inner ℂ y (T y)).re) / 2 := by
  have hs := (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSymmetric
  have hy : CFC.sqrt T (CFC.sqrt T y) = T y := by
    simpa [pow_two] using congrArg (fun U : E →L[ℂ] E => U y)
      (CFC.sq_sqrt T (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT))
  have he : inner ℂ x (T y) = inner ℂ (CFC.sqrt T x) (CFC.sqrt T y) := by
    rw [← hy]
    exact (hs x (CFC.sqrt T y)).symm
  rw [he, Vendor.QuantumTrace.sqrt_inner_eq hT, Vendor.QuantumTrace.sqrt_inner_eq hT]
  have h := norm_inner_le_norm (𝕜 := ℂ) (CFC.sqrt T x) (CFC.sqrt T y)
  nlinarith [sq_nonneg (‖CFC.sqrt T x‖ - ‖CFC.sqrt T y‖)]

/-- Finite positive trace controls every pair of injectively indexed coordinate slices. -/
theorem summable_coefficients {Z : Type*} (T : Operator X) (hT : T.IsPositive)
    (ht : Summable (diagonal (coordinateBasis X) T))
    (i j : Z → X) (hi : Function.Injective i) (hj : Function.Injective j) :
    Summable (fun k => inner ℂ (coordinateBasis X (i k))
      (T (coordinateBasis X (j k)))) := by
  apply ((ht.comp_injective hi).add (ht.comp_injective hj)).div_const 2 |>.of_norm_bounded
  intro k
  exact positive_inner_bound T hT _ _

variable {Y Z : Type*}

def sliceFrame (e : X ≃ Y × Z) (f : d → Option Y) (k : Z) : d → Hilbert X :=
  Entropy.Fix.paddedCoordinate (fun i => (f i).map (fun y => e.symm (y,k)))

def sliceMatrix (e : X ≃ Y × Z) (T : Operator X) (f : d → Option Y) (k : Z) :
    Matrix d d ℂ :=
  fun i j => inner ℂ (sliceFrame e f k i) (T (sliceFrame e f k j))

omit [Fintype d] in
theorem sliceMatrix_hasSum (e : X ≃ Y × Z) (T : Operator X) (S : Operator Y)
    (hT : T.IsPositive) (ht : Summable (diagonal (coordinateBasis X) T))
    (hm : Marginal e T S) (f : d → Option Y) :
    HasSum (sliceMatrix e T f) (fun i j =>
      inner ℂ (Entropy.Fix.paddedCoordinate f i) (S (Entropy.Fix.paddedCoordinate f j))) := by
  apply Pi.hasSum.mpr
  intro i
  apply Pi.hasSum.mpr
  intro j
  cases hi : f i with
  | none => simp [sliceMatrix, sliceFrame, Entropy.Fix.paddedCoordinate, hi]
  | some a =>
    cases hj : f j with
    | none => simp [sliceMatrix, sliceFrame, Entropy.Fix.paddedCoordinate, hj]
    | some b =>
      simp only [sliceMatrix, sliceFrame, Entropy.Fix.paddedCoordinate, hi, hj,
        Option.map_some]
      rw [hm a b]
      exact (summable_coefficients T hT ht _ _
        (e.symm.injective.comp (Prod.mk_right_injective a))
        (e.symm.injective.comp (Prod.mk_right_injective b))).hasSum

/-- The omitted traced slices are positive, so retaining finitely many decreases the matrix. -/
theorem sliceMatrix_sum_le (e : X ≃ Y × Z) (T : Operator X) (S : Operator Y)
    (hT : T.IsPositive) (ht : Summable (diagonal (coordinateBasis X) T))
    (hm : Marginal e T S) (f : d → Option Y) (K : Finset Z) :
    (∑ k ∈ K, sliceMatrix e T f k) ≤ (fun i j =>
      inner ℂ (Entropy.Fix.paddedCoordinate f i) (S (Entropy.Fix.paddedCoordinate f j))) := by
  have h := sliceMatrix_hasSum e T S hT ht hm f
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum K (fun k _ =>
    (Entropy.Fix.positive_gram_matrix T hT (sliceFrame e f k)).nonneg)

theorem slice_embedding_dominated (e : X ≃ Y × Z) (T : Operator X) (S : Operator Y)
    (hT : T.IsPositive) (ht : Summable (diagonal (coordinateBasis X) T))
    (hm : Marginal e T S) (f : d → Option Y)
    (hf : Entropy.Fix.PaddedFrame (Entropy.Fix.paddedCoordinate f)) (K : Finset Z) :
    ContractionDominated S
      (embedMatrix (Entropy.Fix.paddedCoordinate f) (∑ k ∈ K, sliceMatrix e T f k)) := by
  refine ⟨frameProjection (Entropy.Fix.paddedCoordinate f), frameProjection_norm_le _ hf, ?_⟩
  rw [← embed_gram]
  exact embed_mono _ (sliceMatrix_sum_le e T S hT ht hm f K)

def decodedSet {t : Type*} [Fintype t] (g : t → Option Z) : Finset Z :=
by
  classical
  exact Finset.univ.biUnion (fun i => (g i).toFinset)

theorem sum_decodedSet {t M : Type*} [Fintype t] [AddCommMonoid M]
    (g : t → Option Z) (hg : ∀ i j z, g i = some z → g j = some z → i = j)
    (F : Z → M) :
    (∑ z ∈ decodedSet g, F z) = ∑ i, (g i).elim 0 F := by
  classical
  rw [decodedSet, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    cases g i <;> simp
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    exact hij (hg i j z (by simpa using hi) (by simpa using hj))

theorem decoded_slice_dominated {t : Type*} [Fintype t]
    (e : X ≃ Y × Z) (T : Operator X) (S : Operator Y)
    (hT : T.IsPositive) (ht : Summable (diagonal (coordinateBasis X) T))
    (hm : Marginal e T S) (f : d → Option Y)
    (hf : Entropy.Fix.PaddedFrame (Entropy.Fix.paddedCoordinate f))
    (g : t → Option Z) (hg : ∀ i j z, g i = some z → g j = some z → i = j) :
    ContractionDominated S (embedMatrix (Entropy.Fix.paddedCoordinate f)
      (∑ i, (g i).elim 0 (sliceMatrix e T f))) := by
  rw [← sum_decodedSet g hg]
  exact slice_embedding_dominated e T S hT ht hm f hf _

end
end SFLean.Full.W.F2ENT001
