module

public import SFLean.Full.Entropy.Isometry
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace SFLean.Full.W.ENW010

noncomputable section

open scoped BigOperators Topology ComplexConjugate
open SFLean.Full.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem resolution_eigenvector {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) (i : ℕ) : T (v i) = (p i : ℂ) • v i := by
  by_cases hp : p i = 0
  · have hv : v i = 0 := norm_eq_zero.mp (by simpa [hp] using h.2.2.1 i)
    simp [hv]
  have hv : ‖v i‖ = 1 := by simpa [hp] using h.2.2.1 i
  apply (h.2.2.2.2 (v i)).unique
  convert hasSum_ite_eq i ((p i : ℂ) • v i) using 1
  ext j
  by_cases hji : j = i
  · subst j
    simp [inner_self_eq_norm_sq_to_K, hv]
  · simp [hji, h.2.2.2.1 j i hji]

theorem resolution_quadratic {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) (x : E) :
    HasSum (fun i => p i * ‖inner ℂ (v i) x‖ ^ 2) (inner ℂ x (T x)).re := by
  have hh := ((h.2.2.2.2 x).mapL (innerSL ℂ x)).mapL Complex.reCLM
  convert! hh using 1
  ext i
  simp only [Complex.reCLM_apply, innerSL_apply_apply, inner_smul_right]
  rw [← inner_conj_symm x (v i), mul_assoc, Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

theorem eigenvectors_inner_zero {T : E →L[ℂ] E} (hs : T.IsSymmetric)
    {x y : E} {p q : ℝ} (hx : T x = (p : ℂ) • x) (hy : T y = (q : ℂ) • y)
    (hpq : p ≠ q) : inner ℂ x y = 0 := by
  have hh : inner ℂ (T x) y = inner ℂ x (T y) := hs x y
  rw [hx, hy, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hh
  by_contra hz
  exact hpq (Complex.ofReal_injective (mul_right_cancel₀ hz hh))

theorem resolution_function_row {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) (hs : T.IsSymmetric)
    (f : ℝ → ℝ) (hf : f 0 = 0) {x : E} {q : ℝ}
    (hx : T x = (q : ℂ) • x) (hn : ‖x‖ = 1) :
    HasSum (fun i => f (p i) * ‖inner ℂ (v i) x‖ ^ 2) (f q) := by
  by_cases hq : q = 0
  · have hz (i : ℕ) : f (p i) * ‖inner ℂ (v i) x‖ ^ 2 = 0 := by
      by_cases hp : p i = 0
      · simp [hp, hf]
      · have hi := eigenvectors_inner_zero hs (resolution_eigenvector h i) hx
          (show p i ≠ q by simpa [hq] using hp)
        simp [hi]
    simpa only [hz, hq, hf] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  have hh := (resolution_quadratic h x).mul_left (f q / q)
  have he (i : ℕ) : f (p i) * ‖inner ℂ (v i) x‖ ^ 2 =
      (f q / q) * (p i * ‖inner ℂ (v i) x‖ ^ 2) := by
    by_cases hp : p i = q
    · rw [hp, ← mul_assoc, div_mul_cancel₀ _ hq]
    · have hi := eigenvectors_inner_zero hs (resolution_eigenvector h i) hx hp
      simp [hi]
  rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K, hn] at hh
  simpa [← he, div_mul_cancel₀ _ hq] using hh

theorem resolution_function_column {J : Type*} {T : E →L[ℂ] E}
    {v : ℕ → E} {p : ℕ → ℝ} (h : SpectralResolution T v p)
    (c : HilbertBasis J ℂ E) (f : ℝ → ℝ) (hf : f 0 = 0) (i : ℕ) :
    HasSum (fun j => f (p i) * ‖inner ℂ (v i) (c j)‖ ^ 2) (f (p i)) := by
  have hh := (Vendor.QuantumTrace.basis_hasSum_norm_sq c (v i)).mul_left (f (p i))
  by_cases hp : p i = 0
  · simp [hp, hf]
  · have hn : ‖v i‖ = 1 := by simpa [hp] using h.2.2.1 i
    simpa only [norm_inner_symm, hn, one_pow, mul_one] using hh

theorem resolution_eigenvalue_le_one [CompleteSpace E] {I : Type*} (a : HilbertBasis I ℂ E)
    {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ} (hT : Density a T)
    (h : SpectralResolution T v p) (i : ℕ) : p i ≤ 1 := by
  by_cases hp : p i = 0
  · simp [hp]
  have hv : ‖v i‖ = 1 := by simpa [hp] using h.2.2.1 i
  have hh := Vendor.QuantumTrace.quadratic_le_trace_mul_norm_sq a hT.1 hT.2 (v i)
  rw [resolution_eigenvector h i, inner_smul_right, inner_self_eq_norm_sq_to_K, hv] at hh
  simpa using hh

theorem resolution_function_sum {J : Type*} {T : E →L[ℂ] E}
    {v : ℕ → E} {p : ℕ → ℝ} (h : SpectralResolution T v p) (hs : T.IsSymmetric)
    (c : HilbertBasis J ℂ E) (q : J → ℝ) (he : ∀ j, T (c j) = (q j : ℂ) • c j)
    (f : ℝ → ℝ) (hf : f 0 = 0) (hn : ∀ i, 0 ≤ f (p i))
    (hfS : Summable (fun i => f (p i))) :
    HasSum (fun j => f (q j)) (∑' i, f (p i)) := by
  let d : ℕ × J → ℝ := fun ij => f (p ij.1) * ‖inner ℂ (v ij.1) (c ij.2)‖ ^ 2
  have hc (i : ℕ) : HasSum (fun j => d (i, j)) (f (p i)) :=
    resolution_function_column h c f hf i
  have hr (j : J) : HasSum (fun i => d (i, j)) (f (q j)) :=
    resolution_function_row h hs f hf (x := c j) (q := q j) (he j)
      (c.orthonormal.norm_eq_one j)
  have hd : Summable d := (summable_prod_of_nonneg
    (show 0 ≤ d from fun ij => mul_nonneg (hn ij.1) (sq_nonneg _))).2
      ⟨fun i => (hc i).summable, by simpa only [(hc _).tsum_eq] using hfS⟩
  have hsum' : Summable (fun j => ∑' i, d (i, j)) := hd.prod_symm.prod
  have hsum : Summable (fun j => f (q j)) := by
    simpa only [(hr _).tsum_eq] using hsum'
  have htotal : (∑' j, f (q j)) = ∑' i, f (p i) := by
    calc
      _ = ∑' j, ∑' i, d (i, j) := by simp only [(hr _).tsum_eq]
      _ = ∑' i, ∑' j, d (i, j) := Summable.tsum_comm (f := fun i j => d (i, j)) hd
      _ = _ := by simp only [(hc _).tsum_eq]
  exact htotal ▸ hsum.hasSum

theorem SpectralEntropyReconstructionStatement_holds [CompleteSpace E] {I : Type*}
    (a : HilbertBasis I ℂ E) :
    SFLean.Full.Entropy.SpectralEntropyReconstructionStatement a := by
  intro T v p hT h hS
  obtain ⟨J, c, q, _, _, he⟩ :=
    Vendor.QuantumTrace.exists_positive_eigenbasis a hT.1 hT.2
  have hn (i : ℕ) : 0 ≤ Real.negMulLog (p i) :=
    Real.negMulLog_nonneg (h.2.1 i) (resolution_eigenvalue_le_one a hT h i)
  have hs := resolution_function_sum h hT.1.isSymmetric c q he Real.negMulLog
    (by simp) hn hS
  have hdiag : diagonal c (entropyOp T) = fun j => Real.negMulLog (q j) := by
    funext j
    change (inner ℂ (c j) (Vendor.QuantumTrace.entropyOperator T (c j))).re = _
    rw [Vendor.QuantumTrace.entropyOperator_apply_eigenvector hT.1.isSymmetric (he j),
      inner_smul_right, inner_self_eq_norm_sq_to_K, c.orthonormal.norm_eq_one]
    simp
  have ht : HasSum (diagonal c (entropyOp T)) (∑' i, Real.negMulLog (p i)) := by
    simpa only [hdiag] using hs
  have hpos : (entropyOp T).IsPositive := Vendor.QuantumTrace.entropyOperator_positive
    hT.1 (Vendor.QuantumTrace.norm_le_trace a hT.1 hT.2)
  have ha : HasSum (diagonal a (entropyOp T)) (∑' i, Real.negMulLog (p i)) :=
    Vendor.QuantumTrace.hasSum_trace_basis c a hpos ht
  exact ⟨ha.summable, ha.tsum_eq⟩

end

end SFLean.Full.W.ENW010
