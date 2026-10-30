module

public import SFLean.Full.Cycles.DeletionNodes
public import SFLean.Full.Cycles.SectorNodes

@[expose] public section

/-! Elementary geometric, integer, and factorial facts. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Cycles
open SFLean.Full.Defs.Paths

theorem delete_survival : DeleteSurvivalStatement := by
  intro N L a π i x hx t j k hjk
  apply hx t (complementLabels π i j).val (complementLabels π i k).val
  intro h
  exact hjk ((complementLabels π i).injective (Subtype.ext h))

theorem integerPart_integerVector (k : Z3) : integerPart (integerVector k) = k := by
  ext c
  simp [integerPart, integerVector]

theorem integerVector_add (k l : Z3) : integerVector (k + l) = integerVector k + integerVector l := by
  ext c
  simp [integerVector]

theorem integerVector_sum (s : Multiset Z3) :
    integerVector s.sum = (s.map integerVector).sum := by
  induction s using Multiset.induction_on with
  | empty => ext c; simp [integerVector]
  | cons k s ih => simp only [Multiset.sum_cons, Multiset.map_cons, integerVector_add, ih]

theorem factorial_coefficient : FactorialCoefficientStatement := by
  intro N m hm hmn
  have hm0 : m ≠ 0 := by omega
  have hn : (N.choose m * (m - 1).factorial * (N - m).factorial) * m = N.factorial := by
    calc
      _ = N.choose m * (m * (m - 1).factorial) * (N - m).factorial := by ring
      _ = N.factorial := by rw [Nat.mul_factorial_pred hm0, Nat.choose_mul_factorial_mul_factorial hmn]
  have he : ((N.choose m * (m - 1).factorial : ℕ) : ℝ≥0∞) *
      ((N - m).factorial : ℝ≥0∞) * (m : ℝ≥0∞) = (N.factorial : ℝ≥0∞) := by
    exact_mod_cast hn
  apply (ENNReal.mul_left_inj (by exact_mod_cast hm0) (by simp) (c := (m : ℝ≥0∞))).mp
  calc
    _ = (N.factorial : ℝ≥0∞)⁻¹ *
        (((N.choose m * (m - 1).factorial : ℕ) : ℝ≥0∞) *
          ((N - m).factorial : ℝ≥0∞) * (m : ℝ≥0∞)) := by ac_rfl
    _ = 1 := by
      rw [he, ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero N) (by simp)]
    _ = (m : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞) :=
      (ENNReal.inv_mul_cancel (by exact_mod_cast hm0) (by simp)).symm

theorem normalized_cycle_integral (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (F : ∀ m : ℕ, Loop L → ℝ≥0∞) :
    (∫⁻ s, cycleSum N L F s ∂bose N L a β) =
      (partition N L a β)⁻¹ * ∫⁻ s, cycleSum N L F s ∂rawBose N L a β := by
  simp only [bose, lintegral_smul_measure, smul_eq_mul]

end SFLean.Full.Cycles
