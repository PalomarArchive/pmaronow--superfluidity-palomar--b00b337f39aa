module

public import SFLean.Full.Routes.EnvironmentNodes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW007

open SFLean.Full.Routes

theorem disjoint_weight_identity {α : Type*} [DecidableEq α]
    (fs : Finset (Finset α)) (p c : ℝ) (hp : 0 ≤ p)
    (hd : (fs : Set (Finset α)).Pairwise (fun F G => Disjoint F G)) :
    ENNReal.ofReal (p ^ (fs.biUnion id).card) *
        (∏ F ∈ fs, ENNReal.ofReal (Real.exp (c * F.card))) =
      ∏ F ∈ fs, ENNReal.ofReal ((p * Real.exp c) ^ F.card) := by
  rw [Finset.card_biUnion (t := id) hd, ← Finset.prod_pow_eq_pow_sum,
    ENNReal.ofReal_prod_of_nonneg (fun F _ => pow_nonneg hp F.card),
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro F hF
  simp only [id_eq]
  rw [← ENNReal.ofReal_mul (pow_nonneg hp F.card), mul_comm c (F.card : ℝ),
    Real.exp_nat_mul, ← mul_pow]

theorem family_expectation_bound {K : ℕ} (Rc : ℕ) (P Q : List (Cell K))
    (ν : Measure (Finset (Cell K))) (p c : ℝ) (hp : 0 ≤ p) (hr : rare ν p)
    (fs : Finset (Finset (Cell K))) :
    (∫⁻ V, (if (∀ F ∈ fs, admissible Rc P Q F) ∧
          (fs : Set (Finset (Cell K))).Pairwise (fun F G => Disjoint F G) ∧
          (fs.biUnion id) ⊆ V then
        ∏ F ∈ fs, ENNReal.ofReal (Real.exp (c * F.card)) else 0) ∂ν) ≤
      ∏ F ∈ fs, ENNReal.ofReal (activity Rc P Q p c F) := by
  by_cases ha : ∀ F ∈ fs, admissible Rc P Q F
  · by_cases hd : (fs : Set (Finset (Cell K))).Pairwise (fun F G => Disjoint F G)
    · calc
        _ = ∫⁻ V, {V | (fs.biUnion id) ⊆ V}.indicator
            (fun _ => ∏ F ∈ fs, ENNReal.ofReal (Real.exp (c * F.card))) V ∂ν := by
          apply lintegral_congr
          intro V
          by_cases hV : (fs.biUnion id) ⊆ V
          · rw [ite_eq_left ⟨ha, hd, hV⟩, Set.indicator_of_mem hV]
          · rw [ite_eq_right (fun h => hV h.2.2), Set.indicator_of_notMem hV]
        _ ≤ (∏ F ∈ fs, ENNReal.ofReal (Real.exp (c * F.card))) *
            ν {V | (fs.biUnion id) ⊆ V} := lintegral_indicator_const_le _ _
        _ ≤ (∏ F ∈ fs, ENNReal.ofReal (Real.exp (c * F.card))) *
            ENNReal.ofReal (p ^ (fs.biUnion id).card) := mul_le_mul' le_rfl (hr _)
        _ = ∏ F ∈ fs, ENNReal.ofReal ((p * Real.exp c) ^ F.card) := by
          rw [mul_comm]
          exact disjoint_weight_identity fs p c hp hd
        _ = _ := by
          apply Finset.prod_congr rfl
          intro F hF
          rw [activity, ite_eq_left (ha F hF)]
    · simp only [hd, and_false, false_and, ite_false, lintegral_zero]
      exact zero_le
  · simp only [ha, false_and, ite_false, lintegral_zero]
    exact zero_le

theorem DisjointRarityExpectationStatement_holds :
    SFLean.Full.Routes.DisjointRarityExpectationStatement := by
  intro K Rc P Q ν p c _ hp _ hr
  rw [lintegral_tsum (fun fs => (measurable_of_countable _).aemeasurable)]
  exact ENNReal.tsum_le_tsum (family_expectation_bound Rc P Q ν p c hp hr)

end SFLean.Full.W.RTW007
