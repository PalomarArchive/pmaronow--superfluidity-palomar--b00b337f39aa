module

public import SFLean.Full.Entropy.Vendor.GibbsVariational

@[expose] public section

noncomputable section
open scoped BigOperators

namespace SFLean.Full.W.THW062

open Entropy.Vendor.QuantumTrace

theorem overlap_row_product_hasSum {I K : Type*} {a : I → K → ℝ}
    (ha : ∀ i k, 0 ≤ a i k) (hrow : ∀ i, HasSum (a i) 1)
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) {s : ℝ} (hpsum : HasSum p s) :
    HasSum (fun ik : I × K => a ik.1 ik.2 * p ik.1) s := by
  apply StochasticOverlap.hasSum_prod_nonneg
    (fun ik => mul_nonneg (ha ik.1 ik.2) (hp ik.1)) _ hpsum
  intro i
  simpa only [one_mul] using (hrow i).mul_right (p i)

/-- The columns may lose mass. Reference weights equal to zero require zero input mass. -/
theorem entropy_le_crossEntropy_of_overlap {I K : Type*} {a : I → K → ℝ}
    (ha : ∀ i k, 0 ≤ a i k) (hrow : ∀ i, HasSum (a i) 1)
    (hcol : ∀ k, Summable (fun i => a i k))
    (hcol_le : ∀ k, ∑' i, a i k ≤ 1)
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hpsum : HasSum p 1)
    {q : K → ℝ} (hq : ∀ k, 0 ≤ q k) (hqsum : HasSum q 1)
    (hsupport : ∀ i k, q k = 0 → a i k * p i = 0)
    {H C : ℝ} (hH : HasSum (fun i => Real.negMulLog (p i)) H)
    (hC : HasSum (fun k => (∑' i, a i k * p i) * (-Real.log (q k))) C) : H ≤ C := by
  have hp_le (i : I) : p i ≤ 1 := by
    simpa only [hpsum.tsum_eq] using hpsum.summable.le_tsum i (fun j _ => hp j)
  have hlog (k : K) : 0 ≤ -Real.log (q k) := by
    apply neg_nonneg.mpr
    apply Real.log_nonpos (hq k)
    simpa only [hqsum.tsum_eq] using hqsum.summable.le_tsum k (fun j _ => hq j)
  have hP := overlap_row_product_hasSum ha hrow hp hpsum
  have hEnt := overlap_row_product_hasSum ha hrow
    (fun i => Real.negMulLog_nonneg (hp i) (hp_le i)) hH
  have hQcol (k : K) : Summable (fun i => a i k * q k) := (hcol k).mul_right _
  have hQcol_nonneg (k : K) : 0 ≤ ∑' i, a i k * q k :=
    tsum_nonneg (fun i => mul_nonneg (ha i k) (hq k))
  have hQcol_le (k : K) : (∑' i, a i k * q k) ≤ q k := by
    rw [tsum_mul_right]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcol_le k) (hq k)
  have hQouter : Summable (fun k => ∑' i, a i k * q k) :=
    Summable.of_nonneg_of_le hQcol_nonneg hQcol_le hqsum.summable
  let Q : ℝ := ∑' k, ∑' i, a i k * q k
  have hQ : HasSum (fun ik : I × K => a ik.1 ik.2 * q ik.2) Q := by
    apply (Equiv.prodComm K I).hasSum_iff.mp
    exact StochasticOverlap.hasSum_prod_nonneg
      (fun ki => mul_nonneg (ha ki.2 ki.1) (hq ki.1))
      (fun k => (hQcol k).hasSum) hQouter.hasSum
  have hQle : Q ≤ 1 := by
    calc
      Q ≤ ∑' k, q k := Summable.tsum_le_tsum hQcol_le hQouter hqsum.summable
      _ = 1 := hqsum.tsum_eq
  have hCross : HasSum (fun ik : I × K => a ik.1 ik.2 * p ik.1 *
      (-Real.log (q ik.2))) C := by
    apply (Equiv.prodComm K I).hasSum_iff.mp
    apply StochasticOverlap.hasSum_prod_nonneg
      (fun ki => mul_nonneg (mul_nonneg (ha ki.2 ki.1) (hp ki.2)) (hlog ki.1)) _ hC
    intro k
    exact (hP.summable.prod_symm.prod_factor k).hasSum.mul_right _
  let d (ik : I × K) := a ik.1 ik.2 *
    (q ik.2 - p ik.1 + p ik.1 * (-Real.log (q ik.2)) - Real.negMulLog (p ik.1))
  have hd (ik : I × K) : 0 ≤ d ik := by
    by_cases hq0 : q ik.2 = 0
    · by_cases hp0 : p ik.1 = 0
      · simp [d, hq0, hp0]
      · have ha0 : a ik.1 ik.2 = 0 :=
          (mul_eq_zero.mp (hsupport _ _ hq0)).resolve_right hp0
        simp [d, ha0]
    · exact mul_nonneg (ha _ _) (sub_nonneg.mpr
        (negMulLog_le_crossEntropy (hp _) (lt_of_le_of_ne (hq _) (Ne.symm hq0))))
  have hdSum : HasSum d (Q - 1 + C - H) := by
    convert ((hQ.sub hP).add hCross).sub hEnt using 1
    funext ik
    dsimp only [d]
    ring
  have hdtotal : 0 ≤ Q - 1 + C - H := hdSum.tsum_eq ▸ tsum_nonneg hd
  linarith

theorem orthonormal_overlap_properties {I K E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : I → E} (hv : Orthonormal ℂ v) (b : HilbertBasis K ℂ E) :
    (∀ i, HasSum (fun k => ‖inner ℂ (b k) (v i)‖ ^ 2) 1) ∧
    (∀ k, Summable (fun i => ‖inner ℂ (b k) (v i)‖ ^ 2) ∧
      ∑' i, ‖inner ℂ (b k) (v i)‖ ^ 2 ≤ 1) := by
  constructor
  · intro i
    simpa only [hv.norm_eq_one, one_pow] using basis_hasSum_norm_sq b (v i)
  · intro k
    constructor
    · simpa only [norm_inner_symm] using hv.inner_products_summable (b k)
    · simpa only [norm_inner_symm, b.orthonormal.norm_eq_one, one_pow] using
        hv.tsum_inner_products_le (b k)

theorem entropy_le_crossEntropy_of_orthonormal {I K E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : I → E} (hv : Orthonormal ℂ v) (b : HilbertBasis K ℂ E)
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hpsum : HasSum p 1)
    {q : K → ℝ} (hq : ∀ k, 0 ≤ q k) (hqsum : HasSum q 1)
    (hsupport : ∀ i k, q k = 0 → ‖inner ℂ (b k) (v i)‖ ^ 2 * p i = 0)
    {H C : ℝ} (hH : HasSum (fun i => Real.negMulLog (p i)) H)
    (hC : HasSum (fun k =>
      (∑' i, ‖inner ℂ (b k) (v i)‖ ^ 2 * p i) * (-Real.log (q k))) C) : H ≤ C := by
  obtain ⟨hrow, hcol⟩ := orthonormal_overlap_properties hv b
  exact entropy_le_crossEntropy_of_overlap (fun _ _ => sq_nonneg _) hrow
    (fun k => (hcol k).1) (fun k => (hcol k).2) hp hpsum hq hqsum hsupport hH hC

end SFLean.Full.W.THW062
