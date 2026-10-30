module

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0; see LICENSE in this directory.
Provenance: openai/math, commit 1581d4cbdd69a0faf34b2089614fe2a814316a6a.
Source: OAI/InformationTheory/PhotonNumber/GibbsVariational.lean, lines 1–292.
Port: namespace relocation, restricted imports and dependency pruning.
Stochastic overlap requirements are explicit arguments instead of record fields.
Includes the scalar bound from QuantumTrace/Basic.lean:475–488.
-/

public import SFLean.Full.Entropy.Vendor.SpectralGibbs

@[expose] public section

namespace SFLean.Full.Entropy.Vendor

noncomputable section

open scoped ComplexConjugate
open scoped BigOperators ComplexConjugate
open scoped BigOperators ComplexConjugate ENNReal Topology
open scoped BigOperators
open scoped BigOperators ComplexConjugate Classical
open Submodule
open scoped ENNReal

namespace QuantumTrace

section
open scoped BigOperators
open Filter Topology

theorem negMulLog_le_crossEntropy {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    Real.negMulLog p ≤ q - p + p * (-Real.log q) := by
  by_cases hz : p = 0
  · simp [hz, le_of_lt hq]
  have h := mul_le_mul_of_nonneg_left
    (Real.negMulLog_le_one_sub_self (div_nonneg hp hq.le)) hq.le
  change q * (-(p / q) * Real.log (p / q)) ≤ q * (1 - p / q) at h
  rw [Real.log_div hz hq.ne'] at h
  have hl : q * (-(p / q) * (Real.log p - Real.log q)) =
      -p * Real.log p + p * Real.log q := by field_simp; ring
  have hr : q * (1 - p / q) = q - p := by field_simp
  rw [hl, hr] at h
  dsimp [Real.negMulLog]
  linarith

theorem negMulLog_lt_crossEntropy {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hne : p ≠ q) :
    Real.negMulLog p < q - p + p * (-Real.log q) := by
  by_cases hz : p = 0
  · simp [hz, hq]
  have hneq : p/q ≠ 1 := by
    intro h
    exact hne ((div_eq_one_iff_eq hq.ne').mp h)
  have h := mul_lt_mul_of_pos_left
    (Real.negMulLog_lt_one_sub_self (div_nonneg hp hq.le) hneq) hq
  change q * (-(p / q) * Real.log (p / q)) < q * (1 - p / q) at h
  rw [Real.log_div hz hq.ne'] at h
  have hl : q * (-(p / q) * (Real.log p - Real.log q)) =
      -p * Real.log p + p * Real.log q := by field_simp; ring
  have hr : q * (1 - p / q) = q - p := by field_simp
  rw [hl, hr] at h
  dsimp [Real.negMulLog]
  linarith

def IsStochasticOverlap {I J : Type*} (a : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ a i j) ∧ (∀ i, HasSum (a i) 1) ∧ ∀ j, HasSum (fun i => a i j) 1

namespace StochasticOverlap
variable {I J : Type*} (a : I → J → ℝ) (ha : IsStochasticOverlap a)
include ha

theorem hasSum_row_product (p : I → ℝ) {s : ℝ} (hp : HasSum p s) :
    HasSum (fun ij : I × J => a ij.1 ij.2 * p ij.1) s := by
  have hs : Summable (fun ij : I × J => a ij.1 ij.2 * p ij.1) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    constructor
    · intro i
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha.1 i _)] using
        (ha.2.1 i).summable.mul_right |p i|
    · simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha.1 _ _),
        tsum_mul_right, (ha.2.1 _).tsum_eq, one_mul]
      exact hp.summable.norm
  convert hs.hasSum using 1
  rw [hs.tsum_prod]
  simp only [tsum_mul_right, (ha.2.1 _).tsum_eq, one_mul, hp.tsum_eq]

def transpose : J → I → ℝ := fun j i => a i j

theorem transpose_stochastic : IsStochasticOverlap (transpose a) :=
  ⟨fun j i => ha.1 i j, ha.2.2, ha.2.1⟩

theorem hasSum_col_product (q : J → ℝ) {s : ℝ} (hq : HasSum q s) :
    HasSum (fun ij : I × J => a ij.1 ij.2 * q ij.2) s := by
  exact (Equiv.prodComm J I).hasSum_iff.mp (hasSum_row_product (transpose a) (transpose_stochastic a ha) q hq)

omit ha in
theorem hasSum_prod_nonneg {v : I × J → ℝ} {c : I → ℝ} {s : ℝ}
    (hv : ∀ ij, 0 ≤ v ij) (hf : ∀ i, HasSum (fun j => v (i,j)) (c i))
    (hc : HasSum c s) : HasSum v s := by
  have hs : Summable v := (summable_prod_of_nonneg hv).mpr
    ⟨fun i => (hf i).summable, by simpa only [(hf _).tsum_eq] using hc.summable⟩
  convert hs.hasSum using 1
  rw [hs.tsum_prod]
  simp only [(hf _).tsum_eq, hc.tsum_eq]

def diagonal (p : I → ℝ) (j : J) : ℝ := ∑' i, a i j * p i

theorem hasSum_crossEntropy {p : I → ℝ} {q : J → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1)
    (hq : ∀ j, 0 < q j) (hq1 : HasSum q 1)
    {C : ℝ} (hc : HasSum (fun j => diagonal a p j * (-Real.log (q j))) C) :
    HasSum (fun ij : I × J => a ij.1 ij.2 * p ij.1 * (-Real.log (q ij.2))) C := by
  have hpairs := hasSum_row_product a ha p hp1
  have hl (j : J) : 0 ≤ -Real.log (q j) := by
    apply neg_nonneg.mpr
    apply Real.log_nonpos (hq j).le
    rw [← hq1.tsum_eq]
    exact hq1.summable.le_tsum j (fun j _ => (hq j).le)
  apply (Equiv.prodComm J I).hasSum_iff.mp
  apply hasSum_prod_nonneg (c := fun j => diagonal a p j * (-Real.log (q j)))
    (fun ji => mul_nonneg (mul_nonneg (ha.1 _ _) (hp _)) (hl _)) _ hc
  intro j
  exact (hpairs.summable.prod_symm.prod_factor j).hasSum.mul_right _

theorem klein {p : I → ℝ} {q : J → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1)
    (hq : ∀ j, 0 < q j) (hq1 : HasSum q 1)
    {H C : ℝ} (hh : HasSum (fun i => Real.negMulLog (p i)) H)
    (hc : HasSum (fun j => diagonal a p j * (-Real.log (q j))) C) :
    H ≤ C ∧ (H = C → ∀ i j, a i j ≠ 0 → p i = q j) := by
  let d (ij : I × J) : ℝ := a ij.1 ij.2 *
    (q ij.2 - p ij.1 + p ij.1 * (-Real.log (q ij.2)) - Real.negMulLog (p ij.1))
  have hd (ij : I × J) : 0 ≤ d ij :=
    mul_nonneg (ha.1 _ _) (sub_nonneg.mpr (negMulLog_le_crossEntropy (hp _) (hq _)))
  have hdSum : HasSum d (C-H) := by
    have h := (((hasSum_col_product a ha q hq1).sub (hasSum_row_product a ha p hp1)).add
      (hasSum_crossEntropy a ha hp hp1 hq hq1 hc)).sub
      (hasSum_row_product a ha (fun i => Real.negMulLog (p i)) hh)
    convert! h using 1
    · funext ij
      dsimp [d]
      ring
    · ring
  refine ⟨sub_nonneg.mp (hdSum.tsum_eq ▸ tsum_nonneg hd), ?_⟩
  intro he i j hij
  by_contra hne
  have hpos : 0 < d (i,j) := mul_pos (lt_of_le_of_ne (ha.1 i j) (Ne.symm hij))
    (sub_pos.mpr (negMulLog_lt_crossEntropy (hp i) (hq j) hne))
  have hx := hdSum.summable.le_tsum (i,j) (fun ij _ => hd ij)
  rw [hdSum.tsum_eq, he, sub_self] at hx
  exact (not_lt_of_ge hx) hpos

end StochasticOverlap
end

section
open scoped BigOperators
variable {I J : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def basisOverlap (b : HilbertBasis I ℂ E) (c : HilbertBasis J ℂ E) : I → J → ℝ :=
  fun i j => ‖inner ℂ (c j) (b i)‖ ^ 2

theorem basisOverlap_stochastic (b : HilbertBasis I ℂ E) (c : HilbertBasis J ℂ E) :
    IsStochasticOverlap (basisOverlap b c) := by
  refine ⟨fun _ _ => sq_nonneg _, ?_, ?_⟩
  · intro i
    change HasSum (fun j => ‖inner ℂ (c j) (b i)‖^2) 1
    simpa only [b.orthonormal.norm_eq_one, one_pow] using basis_hasSum_norm_sq c (b i)
  · intro j
    change HasSum (fun i => ‖inner ℂ (c j) (b i)‖^2) 1
    simpa only [norm_inner_symm, c.orthonormal.norm_eq_one, one_pow] using
      basis_hasSum_norm_sq b (c j)

theorem basisOverlap_diagonal (b : HilbertBasis I ℂ E) (c : HilbertBasis J ℂ E)
    (T : E →L[ℂ] E) (p : I → ℝ) (he : ∀ i, T (b i) = (p i : ℂ) • b i) (j : J) :
    StochasticOverlap.diagonal (basisOverlap b c) p j = (inner ℂ (c j) (T (c j))).re := by
  have hh := hasSum_quadratic_eigenbasis b T p he (c j)
  simpa only [StochasticOverlap.diagonal, basisOverlap, norm_inner_symm, mul_comm] using hh.tsum_eq

theorem quantum_klein (b : HilbertBasis I ℂ E) (c : HilbertBasis J ℂ E)
    {T S : E →L[ℂ] E} (hs : S.IsSymmetric)
    {p : I → ℝ} {q : J → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1)
    (hq : ∀ j, 0 < q j) (hq1 : HasSum q 1)
    (heT : ∀ i, T (b i) = (p i : ℂ) • b i)
    (heS : ∀ j, S (c j) = (q j : ℂ) • c j)
    {H C : ℝ} (hh : HasSum (fun i => Real.negMulLog (p i)) H)
    (hc : HasSum (fun j => (inner ℂ (c j) (T (c j))).re * (-Real.log (q j))) C) :
    H ≤ C ∧ (H = C → T = S) := by
  have hcc : HasSum (fun j => StochasticOverlap.diagonal (basisOverlap b c) p j * (-Real.log (q j))) C := by
    simpa only [basisOverlap_diagonal b c T p heT] using hc
  obtain ⟨hle, heq⟩ := StochasticOverlap.klein (basisOverlap b c) (basisOverlap_stochastic b c) hp hp1 hq hq1 hh hcc
  refine ⟨hle, ?_⟩
  intro he
  have hcoef (i : I) (j : J) :
      (q j : ℂ) * inner ℂ (c j) (b i) = (p i : ℂ) * inner ℂ (c j) (b i) := by
    by_cases hz : inner ℂ (c j) (b i) = 0
    · simp [hz]
    · rw [heq he i j (by simpa only [basisOverlap, ne_eq, sq_eq_zero_iff,
          norm_eq_zero] using hz)]
  have hb (i : I) : T (b i) = S (b i) := by
    apply c.repr.injective
    apply lp.ext
    funext j
    simp only [c.repr_apply_apply, heT, inner_smul_right]
    have hsym : inner ℂ (S (c j)) (b i) = inner ℂ (c j) (S (b i)) := hs _ _
    rw [← hsym, heS, inner_smul_left]
    simpa only [Complex.conj_ofReal] using (hcoef i j).symm
  ext x
  have ht := T.hasSum (b.hasSum_repr x)
  have hu := S.hasSum (b.hasSum_repr x)
  apply ht.unique
  convert hu using 1
  funext i
  simp only [ContinuousLinearMap.map_smul, hb]

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I J : Type*}

theorem hasSum_entropy_eigenvalues (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ E)
    {T : E →L[ℂ] E} (hp : T.IsPositive)
    (ht : HasSum (fun i => (inner ℂ (a i) (T (a i))).re) 1)
    (p : J → ℝ) (he : ∀ j, T (b j) = (p j : ℂ) • b j) {S : ℝ}
    (hS : HasSum (fun i => (inner ℂ (a i) (entropyOperator T (a i))).re) S) :
    HasSum (fun j => Real.negMulLog (p j)) S := by
  have hh := hasSum_trace_basis a b (entropyOperator_positive hp (norm_le_trace a hp ht)) hS
  have hev (j : J) : (inner ℂ (b j) (entropyOperator T (b j))).re = Real.negMulLog (p j) := by
    rw [entropyOperator_apply_eigenvector hp.isSymmetric (he j), inner_smul_right,
      inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
    simp
  simpa only [hev] using hh

theorem spectral_gibbs_variational [Nonempty J] (a : HilbertBasis I ℂ E)
    (b : HilbertBasis J ℂ E) (u : J → ℝ)
    (hheat : Summable (fun j => Real.exp (-u j)))
    {T : E →L[ℂ] E} (hp : T.IsPositive)
    (ht : HasSum (fun i => (inner ℂ (a i) (T (a i))).re) 1)
    {S K : ℝ} (hS : HasSum (fun i => (inner ℂ (a i) (entropyOperator T (a i))).re) S)
    (hK : HasSum (fun j => u j*(inner ℂ (b j) (T (b j))).re) K) :
    -Real.log (heatPartition u) ≤ K-S ∧
      (K-S = -Real.log (heatPartition u) → T = spectralGibbs b u hheat) := by
  obtain ⟨L, c, p, hpp, hpt, heT⟩ := exists_positive_eigenbasis a hp ht
  have hSp := hasSum_entropy_eigenvalues a c hp ht p heT hS
  have ht' := hasSum_trace_basis a b hp ht
  have hcross : HasSum (fun j => (inner ℂ (b j) (T (b j))).re * (-Real.log (gibbsWeight u j)))
      (K+Real.log (heatPartition u)) := by
    have hh := hK.add (ht'.mul_right (Real.log (heatPartition u)))
    convert! hh using 1
    · funext j
      rw [log_gibbsWeight u hheat]
      ring
    · ring
  obtain ⟨hle, heq⟩ := quantum_klein c b (spectralGibbs_positive b u hheat).isSymmetric
    hpp hpt (gibbsWeight_pos u hheat) (gibbsWeight_hasSum u hheat)
    heT (spectralGibbs_eigen b u hheat) hSp hcross
  exact ⟨by linarith, fun hh => heq (by linarith)⟩

end

variable {J : Type*}

theorem spectral_gibbs_attains {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nonempty J] {I : Type*} (a : HilbertBasis I ℂ E)
    (b : HilbertBasis J ℂ E) (u : J → ℝ) (hu : ∀ j, 0 ≤ u j)
    (hheat : Summable (fun j => Real.exp (-u j)))
    (hhalf : Summable (fun j => Real.exp (-(1/2 : ℝ)*u j))) :
    let ω := spectralGibbs b u hheat
    Summable (fun j => u j*(inner ℂ (b j) (ω (b j))).re) ∧
      Summable (fun i => (inner ℂ (a i) (entropyOperator ω (a i))).re) ∧
      (∑' j, u j*(inner ℂ (b j) (ω (b j))).re) -
        (∑' i, (inner ℂ (a i) (entropyOperator ω (a i))).re) = -Real.log (heatPartition u) := by
  let ω := spectralGibbs b u hheat
  have he (j : J) : (inner ℂ (b j) (ω (b j))).re = gibbsWeight u j := by
    rw [show ω = spectralGibbs b u hheat from rfl, spectralGibbs_eigen,
      inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
    simp
  have hE : Summable (fun j => u j*gibbsWeight u j) := by
    have hh : Summable (fun j => Real.exp (-u j)*u j) := by
      apply Summable.of_nonneg_of_le (fun j => mul_nonneg (Real.exp_nonneg _) (hu j)) _
        (summable_polynomial_heat u hu hhalf)
      intro j
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      nlinarith [sq_nonneg (u j-1)]
    apply (hh.div_const (heatPartition u)).congr
    intro j
    dsimp [gibbsWeight]
    ring
  have hH : HasSum (fun j => Real.negMulLog (gibbsWeight u j))
      ((∑' j, u j*gibbsWeight u j)+Real.log (heatPartition u)) := by
    have hh := hE.hasSum.add ((gibbsWeight_hasSum u hheat).mul_right (Real.log (heatPartition u)))
    convert! hh using 1
    · funext j
      rw [show Real.negMulLog (gibbsWeight u j) = gibbsWeight u j * (-Real.log (gibbsWeight u j)) by
        rw [Real.negMulLog]; ring, log_gibbsWeight u hheat]
      ring
    · ring
  have hHb : HasSum (fun j => (inner ℂ (b j) (entropyOperator ω (b j))).re)
      ((∑' j, u j*gibbsWeight u j)+Real.log (heatPartition u)) := by
    convert! hH using 1
    funext j
    rw [entropyOperator_apply_eigenvector (spectralGibbs_positive b u hheat).isSymmetric
      (spectralGibbs_eigen b u hheat j), inner_smul_right, inner_self_eq_norm_sq_to_K,
      b.orthonormal.norm_eq_one]
    simp
  have hHa := hasSum_trace_basis b a
    (entropyOperator_positive (spectralGibbs_positive b u hheat)
      (norm_le_trace b (spectralGibbs_positive b u hheat) (spectralGibbs_trace_one b u hheat b))) hHb
  refine ⟨?_, hHa.summable, ?_⟩
  · change Summable (fun j => u j*(inner ℂ (b j) (ω (b j))).re)
    simpa only [he] using hE
  · change (∑' j, u j*(inner ℂ (b j) (ω (b j))).re) - _ = _
    simp only [he, hHa.tsum_eq]
    ring

end QuantumTrace
end
end SFLean.Full.Entropy.Vendor
