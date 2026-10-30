module

public import SFLean.Full.Fix2.ENT.SpectralTransport
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace SFLean.Full.W.F2ENT003
noncomputable section
open SFLean.Full.Entropy
open scoped BigOperators ComplexOrder

variable {X d : Type*} [Fintype d] [DecidableEq d]

/-- Finite coordinate synthesis in the original Hilbert space. -/
def synth (v : d → Hilbert X) (z : EuclideanSpace ℂ d) : Hilbert X :=
  ∑ j, z j • v j

theorem inner_synth (v : d → Hilbert X) (M : Matrix d d ℂ)
    (hf : Fix.PaddedFrameMatrix v M) (z : EuclideanSpace ℂ d) (i : d)
    (hi : v i ≠ 0) : inner ℂ (v i) (synth v z) = z i := by
  have hn : ‖v i‖ = 1 := (hf.1 i).resolve_left hi
  have hh (j : d) : inner ℂ (v i) (v j) = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j
      simp [inner_self_eq_norm_sq_to_K, hn]
    · simp [h, hf.2.1 i j h]
  simp [synth, inner_sum, inner_smul_right, hh]

/-- Synthesis preserves inner products when the first vector avoids the zero slots. -/
theorem synth_inner_synth (v : d → Hilbert X) (M : Matrix d d ℂ)
    (hf : Fix.PaddedFrameMatrix v M) (z y : EuclideanSpace ℂ d)
    (hz : ∀ i, v i = 0 → z i = 0) :
    inner ℂ (synth v z) (synth v y) = inner ℂ z y := by
  change inner ℂ (∑ i, z i • v i) (synth v y) = _
  rw [sum_inner, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [inner_smul_left]
  change (∑ i, starRingEnd ℂ (z i) * inner ℂ (v i) (synth v y)) =
    ∑ i, y i * starRingEnd ℂ (z i)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : v i = 0
  · simp [hz i hi]
  · rw [inner_synth v M hf y i hi, mul_comm]

def synthLinear (v : d → Hilbert X) : EuclideanSpace ℂ d →ₗ[ℂ] Hilbert X where
  toFun := synth v
  map_add' z y := by simp [synth, add_smul, Finset.sum_add_distrib]
  map_smul' c z := by simp [synth, mul_smul, Finset.smul_sum]

omit [DecidableEq d] in
theorem synth_inner (v : d → Hilbert X) (z : EuclideanSpace ℂ d) (x : Hilbert X) :
    inner ℂ (synth v z) x =
      inner ℂ z (WithLp.toLp 2 (fun i => inner ℂ (v i) x)) := by
  simp [synth, sum_inner, inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, mul_comm]

theorem embed_apply (v : d → Hilbert X) (M : Matrix d d ℂ) (x : Hilbert X) :
    embedMatrix v M x = synthLinear v
      (M.toEuclideanLin (WithLp.toLp 2 (fun i => inner ℂ (v i) x))) := by
  simp [embedMatrix, synthLinear, synth, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Finset.sum_smul, mul_smul]

/-- A nonzero eigenvalue forces its eigenvector to avoid every zero row. -/
theorem eigenvector_supported (v : d → Hilbert X) (N : Matrix d d ℂ)
    (hN : N.IsHermitian) (hs : ∀ i, v i = 0 → ∀ j, N i j = 0)
    (k : d) (hk : hN.eigenvalues k ≠ 0) :
    ∀ i, v i = 0 → hN.eigenvectorBasis k i = 0 := by
  intro i hi
  have he := congrFun (hN.mulVec_eigenvectorBasis k) i
  have he' : (hN.eigenvalues k : ℂ) * hN.eigenvectorBasis k i = 0 := by
    simpa [Matrix.mulVec, dotProduct, hs i hi] using he.symm
  exact (mul_eq_zero.mp he').resolve_left (Complex.ofReal_ne_zero.mpr hk)

/-- The finite spectral expansion survives synthesis through any coordinate family. -/
theorem embed_spectral_sum (v : d → Hilbert X) (N : Matrix d d ℂ)
    (hN : N.IsHermitian) (x : Hilbert X) :
    embedMatrix v N x = ∑ k,
      ((hN.eigenvalues k : ℂ) * inner ℂ (synth v (hN.eigenvectorBasis k)) x) •
        synth v (hN.eigenvectorBasis k) := by
  let z : EuclideanSpace ℂ d := WithLp.toLp 2 (fun i => inner ℂ (v i) x)
  have he (k : d) : N.toEuclideanLin (hN.eigenvectorBasis k) =
      (hN.eigenvalues k : ℂ) • hN.eigenvectorBasis k := by
    apply PiLp.ext
    intro i
    simpa [Matrix.toLpLin_apply] using congrFun (hN.mulVec_eigenvectorBasis k) i
  rw [embed_apply]
  change synthLinear v (N.toEuclideanLin z) = _
  nth_rw 1 [← hN.eigenvectorBasis.sum_repr' z]
  simp only [map_sum, map_smul, he]
  apply Finset.sum_congr rfl
  intro k _
  rw [← synth_inner v (hN.eigenvectorBasis k) x]
  change (inner ℂ (synth v (hN.eigenvectorBasis k)) x) •
      ((hN.eigenvalues k : ℂ) • synth v (hN.eigenvectorBasis k)) = _
  rw [smul_smul, mul_comm]

theorem spectralResolution_scale (T : Operator X) (w : ℕ → Hilbert X) (q : ℕ → ℝ)
    (hq : SpectralResolution T w q) (t : ℝ) (ht : 0 < t) :
    SpectralResolution ((t : ℂ) • T) w (fun i => t * q i) := by
  refine ⟨fun i j hij => mul_le_mul_of_nonneg_left (hq.1 hij) ht.le,
    fun i => mul_nonneg ht.le (hq.2.1 i), ?_, hq.2.2.2.1, ?_⟩
  · intro i
    simpa only [mul_eq_zero, ne_of_gt ht, false_or] using hq.2.2.1 i
  · intro x
    convert (hq.2.2.2.2 x).const_smul (t : ℂ) using 1
    ext i
    simp only [Complex.ofReal_mul, smul_smul, mul_assoc]

theorem PositivePaddedSpectrumStatementV2_holds (X : Type*) :
    SFLean.Full.Fix2.ENT.PositivePaddedSpectrumStatementV2 X := by
  classical
  intro d _ _ v M hf ht q hq
  obtain ⟨hN, e, hanti, hbound, hvalues, _⟩ := hq
  let N := normalizedMatrix M
  let u : d → Hilbert X := fun k => synth v (hN.eigenvectorBasis k)
  have hs (i : d) (hi : v i = 0) (j : d) : N i j = 0 := by
    simp [N, normalizedMatrix, (hf.2.2.2 i hi j).1]
  have hu (k : d) (hk : hN.eigenvalues k ≠ 0) : ‖u k‖ = 1 := by
    change ‖synth v (hN.eigenvectorBasis k)‖ = 1
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),
      synth_inner_synth v M hf _ _ (eigenvector_supported v N hN hs k hk),
      ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    exact hN.eigenvectorBasis.norm_eq_one k
  have hinside (i : ℕ) (hi : i < Fintype.card d) :
      q i = hN.eigenvalues (e ⟨i, hi⟩) := by
    simpa only [dite_eq_left hi] using hvalues i
  have houtside (i : ℕ) (hi : ¬ i < Fintype.card d) : q i = 0 := by
    simpa only [dite_eq_right hi] using hvalues i
  let w : ℕ → Hilbert X := fun i =>
    if hi : i < Fintype.card d then
      if q i = 0 then 0 else u (e ⟨i, hi⟩)
    else 0
  have hw : SpectralResolution (embedMatrix v N) w q := by
    refine ⟨hanti, fun i => (hbound i).1, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i < Fintype.card d
      · by_cases hz : q i = 0
        · simp [w, hi, hz]
        · simp only [w, dite_eq_left hi, ite_eq_right hz]
          rw [hu _ (by simpa only [← hinside i hi] using hz)]
      · simp [w, hi, houtside i hi]
    · intro i j hij
      by_cases hi : i < Fintype.card d
      · by_cases hj : j < Fintype.card d
        · by_cases hqi : q i = 0
          · simp [w, hi, hqi]
          · by_cases hqj : q j = 0
            · simp [w, hj, hqj]
            · simp only [w, dite_eq_left hi, dite_eq_left hj, ite_eq_right hqi,
                ite_eq_right hqj]
              rw [synth_inner_synth v M hf _ _
                (eigenvector_supported v N hN hs _
                  (by simpa only [← hinside i hi] using hqi))]
              apply hN.eigenvectorBasis.inner_eq_zero
              intro he
              exact hij (congrArg Fin.val (e.injective he))
        · simp [w, hj]
      · simp [w, hi]
    · intro x
      let f : ℕ → Hilbert X := fun i => ((q i : ℂ) * inner ℂ (w i) x) • w i
      have hfinite : HasSum f (∑ i ∈ Finset.range (Fintype.card d), f i) :=
        hasSum_sum_of_ne_finset_zero (by
          intro i hi
          have hi' : ¬ i < Fintype.card d := by
            simpa only [Finset.mem_range] using hi
          simp [f, houtside i hi'])
      convert hfinite using 1
      rw [← Fin.sum_univ_eq_sum_range]
      have hterm (i : Fin (Fintype.card d)) : f i =
          ((hN.eigenvalues (e i) : ℂ) * inner ℂ (u (e i)) x) • u (e i) := by
        by_cases hz : q i = 0
        · simp [f, hz, ← hinside i i.isLt]
        · simp only [f, w, dite_eq_left i.isLt, ite_eq_right hz]
          rw [hinside i i.isLt]
      simp_rw [hterm]
      rw [e.sum_comp (fun k =>
        ((hN.eigenvalues k : ℂ) * inner ℂ (u k) x) • u k)]
      exact embed_spectral_sum v N hN x
  have hscale := spectralResolution_scale (embedMatrix v N) w q hw M.trace.re ht
  have hrecover : (M.trace.re : ℂ) • N = M := by
    ext i j
    simp only [N, normalizedMatrix, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (ne_of_gt ht), Complex.ofReal_one, one_mul]
  have hembed : embedMatrix v ((M.trace.re : ℂ) • N) =
      (M.trace.re : ℂ) • embedMatrix v N := by
    simp only [embedMatrix, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  rw [hrecover] at hembed
  rw [← hembed] at hscale
  exact ⟨w, hscale⟩

end
end SFLean.Full.W.F2ENT003
