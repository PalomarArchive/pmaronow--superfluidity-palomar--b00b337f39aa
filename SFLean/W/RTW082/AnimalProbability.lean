module

public import SFLean.W.RTW082.TraceCounting
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.RTW082
open SFLean.Full.Routes

theorem rooted_tail_one (K m : ℕ) (x : Cell K) (ν : Measure (Cell K → Bool))
    (p : ℝ) (hm : 1 ≤ m) (hp : 0 ≤ p) (hrare : fieldRare ν p) :
    ν {B | B x = true ∧ atLeast m (component 1 {y | B y = true} x)} ≤
      ENNReal.ofReal ((729*p)^m) := by
  let L := (traceLists (2*(m-1)) x).filter fun W => W.toFinset.card = m
  have hsub : {B : Cell K → Bool | B x = true ∧ atLeast m (component 1 {y | B y = true} x)} ⊆
      ⋃ W ∈ L, {B | ∀ y ∈ W.toFinset, B y = true} := by
    intro B hB
    obtain ⟨W, hW, hcard, hbad⟩ := component_trace {y | B y = true} x m hB.1 hm hB.2
    exact Set.mem_iUnion.mpr ⟨W, Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨hW, hcard⟩, fun y hy => hbad hy⟩⟩
  have hcard : L.card ≤ 729^m := by
    calc
      _ ≤ (traceLists (2*(m-1)) x).card := Finset.card_filter_le _ _
      _ ≤ 27^(2*(m-1)) := traceLists_card _ _
      _ = 729^(m-1) := by rw [pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  calc
    _ ≤ ν (⋃ W ∈ L, {B | ∀ y ∈ W.toFinset, B y = true}) := measure_mono hsub
    _ ≤ ∑ W ∈ L, ν {B | ∀ y ∈ W.toFinset, B y = true} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _W ∈ L, ENNReal.ofReal (p^m) := by
      apply Finset.sum_le_sum
      intro W hW
      have hc := (Finset.mem_filter.mp hW).2
      simpa only [hc] using hrare W.toFinset
    _ = ENNReal.ofReal ((L.card:ℝ) * p^m) := by
      simp only [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg L.card),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((729^m:ℕ) * p^m) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hp _)
    _ = _ := by rw [mul_pow]; norm_cast

theorem infinite_component_null_one (K : ℕ) (x : Cell K) (ν : Measure (Cell K → Bool))
    (p : ℝ) (hp : 0 ≤ p) (hsmall : 729*p < 1) (hrare : fieldRare ν p) :
    ν {B | B x = true ∧ (component 1 {y | B y = true} x).Infinite} = 0 := by
  refine ENNReal.eq_zero_of_le_mul_pow (ε := 1)
    (r := ENNReal.ofReal (729*p)) (ENNReal.ofReal_lt_one.mpr hsmall) ?_
  intro n
  rw [ENNReal.coe_one, one_mul, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 729*p)]
  cases n with
  | zero =>
    have hmass : ν Set.univ ≤ 1 := by simpa using hrare ∅
    exact (measure_mono (Set.subset_univ _)).trans (by simpa using hmass)
  | succ n =>
    apply (measure_mono ?_).trans (rooted_tail_one K (n+1) x ν p (by omega) hp hrare)
    intro B hB
    obtain ⟨F, hF, hc⟩ := hB.2.exists_subset_card_eq (n+1)
    exact ⟨hB.1, F, hF, hc.ge⟩

end SFLean.Full.W.RTW082
