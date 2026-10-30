module

public import SFLean.Full.Operators.Fix.Reuse.OPW042.FormBounds

@[expose] public section

noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.Operators.Fix.Reuse.OPW042

section Series
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem exp_series_summable (ev : ℕ → ℝ) (v : ℕ → E)
    (hv : ∀ k, ‖v k‖ ≤ 1) (t : ℝ)
    (hs : Summable (fun k => Real.exp (-t * ev k))) :
    Summable (fun k => (Real.exp (-t * ev k) : ℂ) • v k) := by
  apply hs.of_norm_bounded
  intro k
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hv k)

theorem exp_deriv_series_summable (ev : ℕ → ℝ) (v : ℕ → E)
    (hv : ∀ k, ‖v k‖ ≤ 1) (t : ℝ)
    (hs : Summable (fun k => |ev k| * Real.exp (-t * ev k))) :
    Summable (fun k => ((-ev k * Real.exp (-t * ev k) : ℝ) : ℂ) • v k) := by
  apply hs.of_norm_bounded
  intro k
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (hv k)

theorem exp_between (a s z : ℝ) (hs : s ∈ Ioo a (4 * a)) :
    Real.exp (-s * z) ≤ Real.exp (-a * z) + Real.exp (-(4 * a) * z) := by
  by_cases hz : 0 ≤ z
  · exact (Real.exp_le_exp.mpr (by nlinarith [hs.1])).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (by nlinarith [hs.2])).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)

theorem exp_series_hasDerivAt (ev : ℕ → ℝ) (v : ℕ → E)
    (hv : ∀ k, ‖v k‖ ≤ 1)
    (h0 : ∀ t : ℝ, 0 < t → Summable (fun k => Real.exp (-t * ev k)))
    (h1 : ∀ t : ℝ, 0 < t → Summable (fun k => |ev k| * Real.exp (-t * ev k)))
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => ∑' k, (Real.exp (-s * ev k) : ℂ) • v k)
      (∑' k, ((-ev k * Real.exp (-t * ev k) : ℝ) : ℂ) • v k) t := by
  have hs : t ∈ Ioo (t / 2) (4 * (t / 2)) := by constructor <;> linarith
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k s => (Real.exp (-s * ev k) : ℂ) • v k)
    (g' := fun k s => ((-ev k * Real.exp (-s * ev k) : ℝ) : ℂ) • v k)
    ((h1 (t / 2) (by positivity)).add (h1 (4 * (t / 2)) (by positivity)))
    isOpen_Ioo (convex_Ioo (t / 2) (4 * (t / 2))).isPreconnected ?_ ?_ hs
    (exp_series_summable ev v hv t (h0 t ht)) hs
  · intro k s _
    have h := ((hasDerivAt_id s).neg.mul_const (ev k)).exp.ofReal_comp.smul_const (v k)
    simpa only [Pi.neg_apply, id_eq, neg_mul, one_mul, mul_one, neg_one_mul, mul_neg, mul_comm] using h
  · intro k s hs'
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _)]
    calc
      |ev k| * Real.exp (-s * ev k) * ‖v k‖ ≤ |ev k| * Real.exp (-s * ev k) :=
        mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (hv k)
      _ ≤ |ev k| * (Real.exp (-(t / 2) * ev k) +
          Real.exp (-(4 * (t / 2)) * ev k)) :=
        mul_le_mul_of_nonneg_left (exp_between (t / 2) s (ev k) hs') (abs_nonneg _)
      _ = _ := by ring

end Series

end SFLean.Full.Operators.Fix.Reuse.OPW042
