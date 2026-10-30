module

public import SFLean.Full.Entropy.Vendor.GibbsVariational
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

noncomputable section
open scoped BigOperators

namespace SFLean.Full.W.AFD15
open SFLean.Full.Entropy.Vendor.QuantumTrace

/-- A summable reference distribution may have total mass below one. -/
theorem entropy_le_subprobability_crossEntropy {I : Type*} {p q : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : HasSum p 1) (hqs : Summable q) (hq1 : (∑' i, q i) ≤ 1)
    {S C : ℝ} (hS : HasSum (fun i => Real.negMulLog (p i)) S)
    (hC : HasSum (fun i => p i * (-Real.log (q i))) C) : S ≤ C := by
  have hpoint (i : I) := negMulLog_le_crossEntropy (hp i) (hq i)
  have hsum := (hqs.hasSum.sub hp1).add hC
  have h := hS.summable.tsum_le_tsum hpoint hsum.summable
  rw [hS.tsum_eq, hsum.tsum_eq] at h
  linarith

/-- Scalar Gibbs comparison against an upper bound for the heat sum. -/
theorem gibbs_bound_of_heat_sum {I : Type*} {p e : I → ℝ} {T Z U S : ℝ}
    (hT : 0 < T) (hZ : 0 < Z) (hp : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1)
    (hE : HasSum (fun i => p i * e i) U)
    (hS : HasSum (fun i => Real.negMulLog (p i)) S)
    (hh : Summable (fun i => Real.exp (-e i / T)))
    (hhZ : (∑' i, Real.exp (-e i / T)) ≤ Z) :
    -T * Real.log Z ≤ U - T * S := by
  let q : I → ℝ := fun i => Real.exp (-e i / T) / Z
  have hq (i : I) : 0 < q i := div_pos (Real.exp_pos _) hZ
  have hqs : Summable q := hh.div_const Z
  have hq1 : (∑' i, q i) ≤ 1 := by
    rw [show (∑' i, q i) = (∑' i, Real.exp (-e i / T)) / Z from
      tsum_div_const]
    exact (div_le_one hZ).mpr hhZ
  have hlog (i : I) : -Real.log (q i) = e i / T + Real.log Z := by
    dsimp only [q]
    rw [Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
    ring
  have hcross : HasSum (fun i => p i * (-Real.log (q i)))
      (U / T + Real.log Z) := by
    convert (hE.div_const T).add (hp1.mul_right (Real.log Z)) using 1
    · funext i
      rw [hlog]
      ring
    · ring
  have h := mul_le_mul_of_nonneg_left
    (entropy_le_subprobability_crossEntropy hp hq hp1 hqs hq1 hS hcross) hT.le
  have hcancel : T * (U / T + Real.log Z) = U + T * Real.log Z := by
    field_simp
  rw [hcancel] at h
  linarith

end SFLean.Full.W.AFD15
