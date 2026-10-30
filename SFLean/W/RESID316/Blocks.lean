module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace SFLean.Full.W.RESID316

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def blockVector (v : κ → H) (s : Finset κ) : H :=
  ((Real.sqrt (s.card : ℝ))⁻¹ : ℂ) • ∑ k ∈ s, v k

theorem blockVector_norm (v : κ → H) (hv : Orthonormal ℂ v)
    (s : Finset κ) (hs : s.Nonempty) : ‖blockVector v s‖ = 1 := by
  classical
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hsq : ‖∑ k ∈ s, v k‖ ^ 2 = (s.card : ℝ) := by
    have h := hv.inner_sum (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) s
    have hr := congrArg Complex.re h
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hr
  have hn : ‖∑ k ∈ s, v k‖ = Real.sqrt (s.card : ℝ) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hc.le, hsq]
  rw [blockVector, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), hn,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne']

theorem blockVector_orthogonal (v : κ → H) (hv : Orthonormal ℂ v)
    (s t : Finset κ) (hst : Disjoint s t) :
    inner ℂ (blockVector v s) (blockVector v t) = 0 := by
  classical
  have hzero : inner ℂ (∑ k ∈ s, v k) (∑ k ∈ t, v k) = 0 := by
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro k hk
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro l hl
    exact hv.inner_eq_zero (fun h => Finset.disjoint_left.mp hst hk (h ▸ hl))
  simp only [blockVector, inner_smul_left, inner_smul_right, hzero, mul_zero]

theorem blocks_orthonormal (v : κ → H) (hv : Orthonormal ℂ v)
    (s : ι → Finset κ) (hne : ∀ i, (s i).Nonempty)
    (hdis : Pairwise (fun i l => Disjoint (s i) (s l))) :
    Orthonormal ℂ (fun i => blockVector v (s i)) :=
  ⟨fun i => blockVector_norm v hv (s i) (hne i),
    fun _ _ hil => blockVector_orthogonal v hv _ _ (hdis hil)⟩

theorem blockVector_mass (v : κ → H) (u : H) (s : Finset κ)
    (hs : s.Nonempty)
    (hc : ∀ k ∈ s, ∀ l ∈ s, inner ℂ (v k) u = inner ℂ (v l) u) :
    ‖inner ℂ (blockVector v s) u‖ ^ 2 = ∑ k ∈ s, ‖inner ℂ (v k) u‖ ^ 2 := by
  classical
  obtain ⟨k, hk⟩ := hs
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr ⟨k, hk⟩)
  have hsqrt : (Real.sqrt (s.card : ℝ))⁻¹ * (s.card : ℝ) =
      Real.sqrt (s.card : ℝ) := by
    calc
      _ = (Real.sqrt (s.card : ℝ))⁻¹ * (Real.sqrt (s.card : ℝ) *
          Real.sqrt (s.card : ℝ)) := by rw [← pow_two, Real.sq_sqrt hcard.le]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hcard).ne', one_mul]
  have hi : inner ℂ (blockVector v s) u =
      (Real.sqrt (s.card : ℝ) : ℂ) * inner ℂ (v k) u := by
    simp only [blockVector, inner_smul_left, map_inv₀, Complex.conj_ofReal, sum_inner]
    rw [Finset.sum_congr rfl (fun l hl => hc l hl k hk), Finset.sum_const,
      nsmul_eq_mul, ← mul_assoc]
    congr 1
    exact_mod_cast hsqrt
  rw [hi, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hcard.le]
  rw [Finset.sum_congr rfl (fun l hl => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hc l hl k hk))]
  simp

theorem fibre_block_hasSum (f : κ → ι) (hf : ∀ i, (f ⁻¹' {i}).Finite)
    (hsurj : Function.Surjective f) (v : κ → H) (u : H)
    (hc : ∀ k l, f k = f l → inner ℂ (v k) u = inner ℂ (v l) u)
    {M : ℝ} (hm : HasSum (fun k => ‖inner ℂ (v k) u‖ ^ 2) M) :
    HasSum (fun i => ‖inner ℂ (blockVector v (hf i).toFinset) u‖ ^ 2) M := by
  have h := hm.tsum_fiberwise f
  convert h using 1
  funext i
  have hsum : (∑' k : f ⁻¹' {i}, ‖inner ℂ (v k.val) u‖ ^ 2) =
      ∑ k ∈ (hf i).toFinset, ‖inner ℂ (v k) u‖ ^ 2 := by
    let e : (hf i).toFinset ≃ f ⁻¹' {i} :=
      Equiv.subtypeEquivRight (fun k => (hf i).mem_toFinset)
    rw [← e.tsum_eq (fun k => ‖inner ℂ (v k.val) u‖ ^ 2)]
    exact Finset.tsum_subtype (hf i).toFinset (fun k => ‖inner ℂ (v k) u‖ ^ 2)
  rw [hsum]
  apply blockVector_mass
  · obtain ⟨k, hk⟩ := hsurj i
    exact ⟨k, (hf i).mem_toFinset.mpr hk⟩
  · intro k hk l hl
    exact hc k l (((hf i).mem_toFinset.mp hk).trans ((hf i).mem_toFinset.mp hl).symm)

theorem fibre_block_weighted_hasSum (f : κ → ι) (hf : ∀ i, (f ⁻¹' {i}).Finite)
    (hsurj : Function.Surjective f) (v : κ → H) (u : H) (E : ι → ℝ)
    (hc : ∀ k l, f k = f l → inner ℂ (v k) u = inner ℂ (v l) u)
    {M : ℝ} (hm : HasSum (fun k => E (f k) * ‖inner ℂ (v k) u‖ ^ 2) M) :
    HasSum (fun i => E i * ‖inner ℂ (blockVector v (hf i).toFinset) u‖ ^ 2) M := by
  have h := hm.tsum_fiberwise f
  convert h using 1
  funext i
  have hsum : (∑' k : f ⁻¹' {i}, E (f k.val) * ‖inner ℂ (v k.val) u‖ ^ 2) =
      ∑ k ∈ (hf i).toFinset, E (f k) * ‖inner ℂ (v k) u‖ ^ 2 := by
    let e : (hf i).toFinset ≃ f ⁻¹' {i} :=
      Equiv.subtypeEquivRight (fun k => (hf i).mem_toFinset)
    rw [← e.tsum_eq (fun k => E (f k.val) * ‖inner ℂ (v k.val) u‖ ^ 2)]
    exact Finset.tsum_subtype (hf i).toFinset (fun k => E (f k) * ‖inner ℂ (v k) u‖ ^ 2)
  rw [hsum, blockVector_mass v u (hf i).toFinset ?_ ?_, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [show f k = i from (hf i).mem_toFinset.mp hk]
  · obtain ⟨k, hk⟩ := hsurj i
    exact ⟨k, (hf i).mem_toFinset.mpr hk⟩
  · intro k hk l hl
    exact hc k l (((hf i).mem_toFinset.mp hk).trans ((hf i).mem_toFinset.mp hl).symm)

end SFLean.Full.W.RESID316
