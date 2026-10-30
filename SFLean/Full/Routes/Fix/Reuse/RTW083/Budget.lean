module

-- Reused proof work from RTW083.
public import SFLean.Full.Routes.Fix.Reuse.RTW083.Tails

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW083

open SFLean.Full.Routes

def occurrenceSquare (P : List Vertex) (B : Vertex → Bool) : ℕ :=
  (P.map fun z => (component 1 {a | B a = true} z).ncard^2).sum

theorem measurable_occurrenceSquare (P : List Vertex) : Measurable (occurrenceSquare P) := by
  induction P with
  | nil => exact measurable_const
  | cons x P ih =>
    exact ((measurable_component_ncard 1 x).pow_const 2).add ih

theorem occurrenceSquare_integral_le (P : List Vertex) (ν : Measure (Vertex → Bool))
    (M : ℝ≥0∞)
    (hm : ∀ x ∈ P, (∫⁻ B,
      ENNReal.ofReal (((component 1 {a | B a = true} x).ncard : ℝ)^2) ∂ν) ≤ M) :
    (∫⁻ B, ENNReal.ofReal (occurrenceSquare P B : ℝ) ∂ν) ≤ P.length * M := by
  induction P with
  | nil => simp [occurrenceSquare]
  | cons x P ih =>
    have he : (fun B => ENNReal.ofReal (occurrenceSquare (x :: P) B : ℝ)) =
        fun B => ENNReal.ofReal (((component 1 {a | B a = true} x).ncard : ℝ)^2) +
          ENNReal.ofReal (occurrenceSquare P B : ℝ) := by
      funext B
      simp only [occurrenceSquare, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_pow]
      exact ENNReal.ofReal_add (by positivity) (by positivity)
    rw [he, lintegral_add_left (measurable_component_square x)]
    calc
      _ ≤ M + P.length * M := add_le_add (hm x (by simp))
        (ih fun y hy => hm y (by simp [hy]))
      _ = _ := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

theorem ae_component_finite (ν : Measure (Vertex → Bool)) (x : Vertex)
    (hnull : ν {B | B x = true ∧ (component 1 {z | B z = true} x).Infinite} = 0) :
    ∀ᵐ B ∂ν, (component 1 {z | B z = true} x).Finite := by
  apply ae_iff.mpr
  apply measure_mono_null _ hnull
  intro B hB
  change ¬ (component 1 {z | B z = true} x).Finite at hB
  refine ⟨?_, hB⟩
  by_contra hx
  have he := component_empty_of_not_mem 1 {z | B z = true} x hx
  exact hB (he ▸ Set.finite_empty)

theorem budget_failure_le_occurrence (n : ℕ) (P : List Vertex) (B : Vertex → Bool)
    (hf : ∀ x, (component 1 {z | B z = true} x).Finite)
    (hB : ¬ budgetOK n {z | B z = true} P) : n ≤ occurrenceSquare P B := by
  have hfin : ∀ C ∈ metComponents {z | B z = true} P, C.Finite := by
    intro C hC
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hC)
    exact hf x
  have hbad : n < ∑ C ∈ metComponents {z | B z = true} P, C.ncard^2 := by
    exact Nat.lt_of_not_ge fun h => hB ⟨hfin, h⟩
  exact hbad.le.trans (budget_sum_le_occurrences _ _)

theorem budget_tail_of_moments (n : ℕ) (hn : 0 < n) (P : List Vertex)
    (ν : Measure (Vertex → Bool)) (M : ℝ≥0∞)
    (hnull : ∀ x, ν {B | B x = true ∧ (component 1 {z | B z = true} x).Infinite} = 0)
    (hm : ∀ x ∈ P, (∫⁻ B,
      ENNReal.ofReal (((component 1 {a | B a = true} x).ncard : ℝ)^2) ∂ν) ≤ M) :
    ν {B | ¬ budgetOK n {z | B z = true} P} ≤ (P.length * M) / n := by
  have hf : ∀ᵐ B ∂ν, ∀ x, (component 1 {z | B z = true} x).Finite :=
    ae_all_iff.mpr fun x => ae_component_finite ν x (hnull x)
  have hsub : ν {B | ¬ budgetOK n {z | B z = true} P} ≤
      ν {B | (n : ℝ≥0∞) ≤ ENNReal.ofReal (occurrenceSquare P B : ℝ)} := by
    apply measure_mono_ae
    filter_upwards [hf] with B hB
    intro hbad
    have h := budget_failure_le_occurrence n P B hB hbad
    simpa only [ENNReal.ofReal_natCast] using
      (show (n : ℝ≥0∞) ≤ (occurrenceSquare P B : ℕ) from by exact_mod_cast h)
  have hmeas : Measurable (fun B => ENNReal.ofReal (occurrenceSquare P B : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => ENNReal.ofReal (k : ℝ))).comp
      (measurable_occurrenceSquare P)
  exact hsub.trans ((meas_ge_le_lintegral_div (μ := ν) hmeas.aemeasurable
    (ε := (n : ℝ≥0∞)) (by exact_mod_cast hn.ne') (by simp)).trans
      (ENNReal.div_le_div_right (occurrenceSquare_integral_le P ν M hm) _))

theorem areaBudgetTail_of_dependencies (hsecond : ComponentSecondMomentStatement)
    (hclosure : AreaClosureStatement) (hinfinite : InfiniteComponentNullStatement) :
    AreaBudgetTailStatement := by
  intro H hH x ω ν p hν hp hsmall hrare
  have hn : 0 < H/64 := by omega
  have hq : ((2 * 1 + 1 : ℕ)^6 : ℝ) * p < 1 := by norm_num at *; linarith
  have hnull : ∀ y : Vertex,
      ν {B | B y = true ∧ (component 1 {z | B z = true} y).Infinite} = 0 := by
    intro y
    exact hinfinite 0 1 y ν p (Or.inl rfl) (by norm_num) hν hp hq hrare
  have hmoment := fun y : Vertex =>
    hsecond 0 y ν p (Or.inl rfl) hν hp hsmall hrare
  have ht := budget_tail_of_moments (H/64) hn (polygon H x ω) ν
    (ENNReal.ofReal (∑' m : ℕ, ((m+1:ℝ)^2)*(729*p)^(m+1))) hnull (fun y _ => hmoment y)
  refine ht.trans ?_
  have hlen := (hclosure H hH x ω).2.1
  calc
    _ ≤ (((20 : ℕ) * (H/64) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (∑' m : ℕ, ((m+1:ℝ)^2)*(729*p)^(m+1)) /
          ((H/64 : ℕ) : ℝ≥0∞) := by
      apply ENNReal.div_le_div_right
      apply mul_le_mul'
      · exact_mod_cast hlen
      · exact le_rfl
    _ = ENNReal.ofReal (20 * ∑' m : ℕ, ((m+1:ℝ)^2)*(729*p)^(m+1)) := by
      rw [Nat.cast_mul, mul_assoc, mul_comm ((H/64 : ℕ) : ℝ≥0∞), ← mul_assoc,
        ENNReal.mul_div_cancel_right (by exact_mod_cast hn.ne') (by simp)]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      norm_num

theorem areaBudgetTail_of_animalTail_and_closure (htail : AnimalTailStatement)
    (hclosure : AreaClosureStatement) : AreaBudgetTailStatement :=
  areaBudgetTail_of_dependencies (componentSecondMoment_of_animalTail htail) hclosure
    (infiniteComponentNull_of_animalTail htail)

end SFLean.Full.Routes.Fix.Reuse.RTW083
