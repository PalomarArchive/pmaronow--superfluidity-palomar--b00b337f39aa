module

public import SFLean.W.RTW038.Traversal
public import SFLean.W.RTW038.FiniteTraces

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW038

open SFLean.Full.Routes

theorem AnimalTailStatement_holds : SFLean.Full.Routes.AnimalTailStatement := by
  intro K r m x ν p _hK _hr hm _hprob hp hrare
  let A := (walkLists r (2 * (m - 1)) x).filter fun W => W.toFinset.card = m
  have cover : {B : Cell K → Bool | B x = true ∧
      atLeast m (component r {y | B y = true} x)} ⊆
      ⋃ W ∈ A, {B | ∀ y ∈ W.toFinset, B y = true} := by
    intro B hB
    obtain ⟨W, hhead, hchain, hlen, hcard, hbad⟩ :=
      component_trace {y | B y = true} x hB.1 hm hB.2
    refine Set.mem_iUnion.mpr ⟨W, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨mem_walkLists hhead hchain hlen, hcard⟩
    · intro y hy
      exact hbad y (List.mem_toFinset.mp hy)
  have hc : A.card ≤ ((2 * r + 1) ^ 6) ^ m := by
    calc
      A.card ≤ (walkLists r (2 * (m - 1)) x).card := Finset.card_filter_le _ _
      _ ≤ ((2 * r + 1) ^ 3) ^ (2 * (m - 1)) := walkLists_card _ _ _
      _ = (2 * r + 1) ^ (6 * (m - 1)) := by
        rw [← pow_mul]
        congr 1
        omega
      _ ≤ (2 * r + 1) ^ (6 * m) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      _ = ((2 * r + 1) ^ 6) ^ m := pow_mul _ _ _
  calc
    ν {B | B x = true ∧ atLeast m (component r {y | B y = true} x)} ≤
        ν (⋃ W ∈ A, {B | ∀ y ∈ W.toFinset, B y = true}) := measure_mono cover
    _ ≤ ∑ W ∈ A, ν {B | ∀ y ∈ W.toFinset, B y = true} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _W ∈ A, ENNReal.ofReal (p ^ m) := by
      apply Finset.sum_le_sum
      intro W hW
      simpa only [(Finset.mem_filter.mp hW).2] using hrare W.toFinset
    _ = (A.card : ℝ≥0∞) * ENNReal.ofReal (p ^ m) := by simp
    _ ≤ ((((2 * r + 1) ^ 6) ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (p ^ m) :=
      mul_le_mul' (Nat.cast_le.mpr hc) le_rfl
    _ = ENNReal.ofReal (((2 * r + 1 : ℕ) ^ 6 * p) ^ m) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      simp only [Nat.cast_pow, mul_pow]

end SFLean.Full.W.RTW038
