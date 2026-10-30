module

-- Reused proof work from RTW106.
public import SFLean.Full.Routes.Splits
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW106

open SFLean.Full.Routes

def componentCost (B : Set Vertex) (P : List Vertex) : ℕ :=
  ∑ C ∈ metComponents B P, C.ncard ^ 2

theorem metComponents_mono {B : Set Vertex} {P Q : List Vertex}
    (h : cells P ⊆ cells Q) : metComponents B P ⊆ metComponents B Q := by
  intro C hC
  simp only [metComponents, List.mem_toFinset, List.mem_map, List.mem_filter] at hC ⊢
  obtain ⟨z, ⟨hz, hzB⟩, rfl⟩ := hC
  exact ⟨z, ⟨h hz, hzB⟩, rfl⟩

theorem componentCost_mono {B : Set Vertex} {P Q : List Vertex}
    (h : cells P ⊆ cells Q) : componentCost B P ≤ componentCost B Q := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (metComponents_mono h) (by intros; omega)

theorem componentCost_le_budget {n : ℕ} {B : Set Vertex} {P : List Vertex}
    (h : budgetOK n B P) : componentCost B P ≤ n := h.2

theorem linear_cost_le_square_cost (S : Finset (Set Vertex)) :
    ∑ C ∈ S, C.ncard ≤ ∑ C ∈ S, C.ncard ^ 2 := by
  apply Finset.sum_le_sum
  intro C _
  nlinarith [sq_nonneg (C.ncard : ℤ)]

theorem erased_cost {S T : Finset (Set Vertex)} {C : Set Vertex}
    (hC : C ∈ S) (hT : T ⊆ S.erase C) :
    (∑ D ∈ T, D.ncard ^ 2) + C.ncard ^ 2 ≤ ∑ D ∈ S, D.ncard ^ 2 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg hT
    (by intros; omega : ∀ D ∈ S.erase C, D ∉ T → 0 ≤ D.ncard ^ 2)
  have hs := Finset.sum_erase_add S (fun D => D.ncard ^ 2) hC
  omega

theorem arcArea_iterate_bound (B : Set Vertex) (W : List Vertex) (N : ℕ)
    (potential : List Vertex → ℕ)
    (hstep : ∀ t < N,
      |arcArea (spliceStep B ((spliceStep B)^[t] W)) -
          arcArea ((spliceStep B)^[t] W)| ≤
        64 * ((potential ((spliceStep B)^[t] W) : ℝ) -
          potential (spliceStep B ((spliceStep B)^[t] W)))) :
    |arcArea ((spliceStep B)^[N] W) - arcArea W| ≤ 64 * potential W := by
  have hsum : ∀ t ≤ N,
      |arcArea ((spliceStep B)^[t] W) - arcArea W| ≤
        64 * ((potential W : ℝ) - potential ((spliceStep B)^[t] W)) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hi := ih (by omega)
      have hs := hstep t (by omega)
      rw [Function.iterate_succ_apply']
      calc
        _ ≤ |arcArea (spliceStep B ((spliceStep B)^[t] W)) -
              arcArea ((spliceStep B)^[t] W)| +
            |arcArea ((spliceStep B)^[t] W) - arcArea W| := abs_sub_le _ _ _
        _ ≤ 64 * ((potential W : ℝ) -
              potential (spliceStep B ((spliceStep B)^[t] W))) := by linarith
  have h := hsum N le_rfl
  have hp : 0 ≤ (potential ((spliceStep B)^[N] W) : ℝ) := Nat.cast_nonneg _
  linarith

theorem length_iterate_bound (B : Set Vertex) (W : List Vertex) (N : ℕ)
    (potential : List Vertex → ℕ)
    (hstep : ∀ t < N,
      (spliceStep B ((spliceStep B)^[t] W)).length +
        26 * potential (spliceStep B ((spliceStep B)^[t] W)) ≤
      ((spliceStep B)^[t] W).length + 26 * potential ((spliceStep B)^[t] W)) :
    ((spliceStep B)^[N] W).length ≤ W.length + 26 * potential W := by
  have hsum : ∀ t ≤ N,
      ((spliceStep B)^[t] W).length + 26 * potential ((spliceStep B)^[t] W) ≤
        W.length + 26 * potential W := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hi := ih (by omega)
      have hs := hstep t (by omega)
      rw [Function.iterate_succ_apply']
      omega
  have h := hsum N le_rfl
  omega

theorem area_terminal_bound (n : ℕ) (hn : 256 ≤ n) (A₀ A : ℝ)
    (h₀ : (63 : ℝ) / 16 * n ^ 2 - 4 * n ≤ A₀)
    (h : |A - A₀| ≤ 256 * n) : 2 * (n : ℝ) ^ 2 ≤ A := by
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have he := (abs_le.mp h).1
  nlinarith

end SFLean.Full.Routes.Fix.Reuse.RTW106
