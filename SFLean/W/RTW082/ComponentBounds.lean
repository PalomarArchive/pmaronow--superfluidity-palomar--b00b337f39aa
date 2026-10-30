module

public import SFLean.Full.Routes.RouterNodes
public import SFLean.W.RTW082.AnimalProbability
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.RTW082
open SFLean.Full.Routes

theorem shifted_square_summable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun m : ℕ => ((m+1:ℝ)^2) * q^(m+1)) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hs : Summable (fun n : ℕ => (n:ℝ)^2 * q^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^2 * q^n) 1).2 hs

theorem component_atom_subset_tail {K : ℕ} (x : Cell K) (m : ℕ) :
    {B : Cell K → Bool | (component 1 {z | B z = true} x).ncard = m+1} ⊆
      {B | B x = true ∧ atLeast (m+1) (component 1 {z | B z = true} x)} := by
  intro B hB
  have hn : (component 1 {z | B z = true} x).ncard ≠ 0 := by
    rw [hB]
    omega
  have hfin := Set.finite_of_ncard_ne_zero hn
  obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero hn
  refine ⟨hy.1, hfin.toFinset, ?_, ?_⟩
  · simp
  · simpa only [Set.ncard_eq_toFinset_card _ hfin, hB] using hB.ge

theorem second_moment_from_atoms {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (N : Ω → ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hprob : ∀ m : ℕ, ν {B | N B = m+1} ≤ ENNReal.ofReal (q^(m+1))) :
    (∫⁻ B, ENNReal.ofReal ((N B : ℝ)^2) ∂ν) ≤
      ENNReal.ofReal (∑' m : ℕ, (m+1:ℝ)^2 * q^(m+1)) := by
  let E : ℕ → Set Ω := fun m => toMeasurable ν {B | N B = m+1}
  let f : ℕ → Ω → ℝ≥0∞ := fun m =>
    (E m).indicator (fun _ => ENNReal.ofReal ((m+1:ℝ)^2))
  have hf : ∀ m, Measurable (f m) := fun m =>
    measurable_const.indicator (measurableSet_toMeasurable _ _)
  calc
    _ ≤ ∫⁻ B, ∑' m : ℕ, f m B ∂ν := by
      apply lintegral_mono
      intro B
      by_cases hzero : N B = 0
      · simp [hzero]
      · have hN : N B = (N B-1)+1 := by omega
        have hE : B ∈ E (N B-1) := subset_toMeasurable ν _ hN
        calc
          _ = f (N B-1) B := by
            have hc : (N B : ℝ) = (N B-1 : ℕ)+1 := by exact_mod_cast hN
            dsimp only [f]
            rw [Set.indicator_of_mem hE, ← hc]
          _ ≤ _ := ENNReal.le_tsum (f := fun m => f m B) (N B-1)
    _ = ∑' m : ℕ, ∫⁻ B, f m B ∂ν := lintegral_tsum (fun m => (hf m).aemeasurable)
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((m+1:ℝ)^2 * q^(m+1)) := by
      apply ENNReal.tsum_le_tsum
      intro m
      rw [show (∫⁻ B, f m B ∂ν) =
        ENNReal.ofReal ((m+1:ℝ)^2) * ν {B | N B = m+1} by
          change (∫⁻ B, (toMeasurable ν {B | N B = m+1}).indicator
              (fun _ => ENNReal.ofReal ((m+1:ℝ)^2)) B ∂ν) = _
          rw [lintegral_indicator_const (measurableSet_toMeasurable _ _),
            measure_toMeasurable]]
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      exact mul_le_mul' le_rfl (hprob m)
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg
      (fun _ => mul_nonneg (sq_nonneg _) (pow_nonneg hq0 _))
      (shifted_square_summable hq0 hq1)).symm

theorem componentSecondMoment_of_animalTail (htail : AnimalTailStatement) :
    ComponentSecondMomentStatement := by
  intro K x ν p hK hν hp hsmall hrare
  apply second_moment_from_atoms ν (fun B => (component 1 {z | B z = true} x).ncard)
    (729*p) (by positivity) (by linarith)
  intro m
  exact (measure_mono (component_atom_subset_tail x m)).trans
    (by convert htail K 1 (m+1) x ν p hK (by omega) (by omega) hν hp hrare using 1; norm_num)

theorem ComponentSecondMomentStatement_holds :
    SFLean.Full.Routes.ComponentSecondMomentStatement := by
  intro K x ν p _ _ hp hsmall hrare
  apply second_moment_from_atoms ν (fun B => (component 1 {z | B z = true} x).ncard)
    (729*p) (by positivity) (by linarith)
  intro m
  exact (measure_mono (component_atom_subset_tail x m)).trans
    (rooted_tail_one K (m+1) x ν p (by omega) hp hrare)

end SFLean.Full.W.RTW082
