module

public import SFLean.Full.NCRI.InsertionRefinements
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace SFLean.Full.W.LNX029

lemma inverse_half_eq (x : ℝ) (hx : 0 ≤ x) :
    x ^ (-(1/2) : ℝ) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg, Real.sqrt_eq_rpow]
  exact hx

lemma three_halves_tail (N : ℕ) (hN : 1 ≤ N) :
    (∑' k : ℕ, ((k+N : ℕ) : ℝ) ^ (-(3/2) : ℝ)) ≤
      3/(Real.sqrt (N : ℝ)) := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : Summable (fun k : ℕ => (k : ℝ) ^ (-(3/2) : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hshift := (summable_nat_add_iff N).mpr hsum
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(3/2) : ℝ)) (Ici (N : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hpos.trans_le hx) hxy (by norm_num)
  have hbound := hanti.tsum_comp_add_le_integral N
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3/2) : ℝ) < -1) hpos)
    (fun x hx => Real.rpow_nonneg (hpos.le.trans hx.le) _)
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-(3/2) : ℝ) < -1) hpos] at hbound
  norm_num only [show (-(3/2) : ℝ)+1 = -(1/2) by norm_num] at hbound
  rw [inverse_half_eq _ hpos.le] at hbound
  have hfirst : (N : ℝ) ^ (-(3/2) : ℝ) ≤ (Real.sqrt (N : ℝ))⁻¹ := by
    rw [← inverse_half_eq _ hpos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)
  rw [hshift.tsum_eq_zero_add]
  simp only [Nat.zero_add]
  have heq : (∑' k : ℕ, ((k+1+N : ℕ) : ℝ) ^ (-(3/2) : ℝ)) =
      ∑' k : ℕ, ((k+N+1 : ℕ) : ℝ) ^ (-(3/2) : ℝ) := by
    apply tsum_congr
    intro k
    congr 2
    omega
  rw [heq]
  change _ + _ ≤ _
  simp only [div_eq_mul_inv] at hbound ⊢
  linarith

lemma tsum_tail_eq (f : ℕ → ℝ) (hf : Summable f) (N : ℕ) :
    (∑' k : ℕ, if N ≤ k then f k else 0) = ∑' k : ℕ, f (k+N) := by
  have hg : Summable (fun k : ℕ => if N ≤ k then f k else 0) := by
    apply (hf.indicator {k | N ≤ k}).congr
    intro k
    by_cases hk : N ≤ k <;> simp [hk]
  have hz : (∑ k ∈ Finset.range N, if N ≤ k then f k else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hk))
  have h := hg.sum_add_tsum_nat_add N
  rw [hz, zero_add] at h
  exact h.symm.trans (tsum_congr fun k => ite_eq_left (Nat.le_add_left N k))

lemma inverse_three_halves_eq (x : ℝ) (hx : 0 < x) :
    x ^ (-(3/2) : ℝ) = (x*Real.sqrt x)⁻¹ := by
  calc
    _ = x ^ (-1 : ℝ) * x ^ (-(1/2) : ℝ) := by
      rw [← Real.rpow_add hx]
      norm_num
    _ = _ := by rw [Real.rpow_neg_one, inverse_half_eq x hx.le, mul_inv]

theorem MeshTailStatement_holds : SFLean.Full.NCRI.Local.MeshTailStatement := by
  intro τ h hτ hh hτh
  let N := ⌈h/(2*τ)⌉₊
  have hratio : 1 ≤ h/(2*τ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hceil : h/(2*τ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN : 1 ≤ N := by exact_mod_cast hratio.trans hceil
  have hsum : Summable (fun k : ℕ => (k : ℝ) ^ (-(3/2) : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hscale : ∀ k : ℕ, ((k : ℝ)*τ) ^ (-(3/2) : ℝ) =
      τ ^ (-(3/2) : ℝ) * (k : ℝ) ^ (-(3/2) : ℝ) := by
    intro k
    rw [Real.mul_rpow (Nat.cast_nonneg k) hτ.le, mul_comm]
  have hfactor : (∑' k : ℕ, if N ≤ k then ((k : ℝ)*τ) ^ (-(3/2) : ℝ) else 0) =
      τ ^ (-(3/2) : ℝ) * ∑' k : ℕ, ((k+N : ℕ) : ℝ) ^ (-(3/2) : ℝ) := by
    calc
      _ = ∑' k : ℕ, τ ^ (-(3/2) : ℝ) *
          (if N ≤ k then (k : ℝ) ^ (-(3/2) : ℝ) else 0) := by
        apply tsum_congr
        intro k
        split_ifs <;> simp [hscale]
      _ = _ := by rw [tsum_mul_left, tsum_tail_eq _ hsum N]
  change (∑' k : ℕ, if N ≤ k then ((k : ℝ)*τ) ^ (-(3/2) : ℝ) else 0) ≤ _
  rw [hfactor]
  have hsqrt : Real.sqrt (h/(2*τ)) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hceil
  have hsqrtpos : 0 < Real.sqrt (h/(2*τ)) := Real.sqrt_pos.mpr (by positivity)
  have htail := (three_halves_tail N hN).trans
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) hsqrtpos hsqrt)
  calc
    _ ≤ τ ^ (-(3/2) : ℝ) * (3/Real.sqrt (h/(2*τ))) :=
      mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg hτ.le _)
    _ = _ := by
      rw [inverse_three_halves_eq τ hτ, Real.sqrt_div hh.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp

end SFLean.Full.W.LNX029
