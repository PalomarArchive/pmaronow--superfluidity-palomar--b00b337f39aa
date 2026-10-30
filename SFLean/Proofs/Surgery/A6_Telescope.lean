module

public import SFLean.Proofs.Surgery.A6_Counts
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Accessibility relaxation and the finite denominator telescope for Lemma 7.12. -/
noncomputable section
open Finset
open scoped Classical NNReal
namespace SFLean.Surgery.A6
variable {I J Cell Grp : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} {a : Grp}
variable {γ γ' : Route G}

theorem first_test (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a)
    (σ : I ≃ J) (k : Fin γ.cells.length)
    (h : D.A (ℓ k).1 (ract σ ℓ'.perm (ℓ k).1) = true) :
    γ.cells[k] ∈ sharedCells D ℓ ℓ' ∨ D.A (ℓ k).1 (σ (ℓ k).1) = true := by
  by_cases hi : (ℓ k).1 ∈ ℓ'.selected
  · left
    rw [← (ℓ k).2.1]
    exact shared_of_mem ℓ ℓ' (label_mem ℓ k) hi
  · right
    simpa [ract, perm_fixed ℓ' hi] using h

theorem second_test (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a)
    (σ : I ≃ J) (k : Fin γ'.cells.length)
    (h : D.A (ℓ' k).1 (ract σ (conjugate ℓ.perm ℓ'.perm) (ℓ' k).1) = true) :
    γ'.cells[k] ∈ sharedCells D ℓ ℓ' ∨
      γ'.cells[predecessor γ' k] ∈ sharedCells D ℓ ℓ' ∨
      D.A (ℓ' k).1 (σ (ℓ' k).1) = true := by
  by_cases hi : (ℓ' (predecessor γ' k)).1 ∈ ℓ.selected
  · right; left
    rw [← (ℓ' (predecessor γ' k)).2.1]
    exact shared_of_mem ℓ ℓ' hi (label_mem ℓ' _)
  · right; right
    have he : conjugate ℓ.perm ℓ'.perm (ℓ' k).1 = (ℓ' k).1 := by
      simp only [conjugate, Equiv.Perm.mul_apply, perm_predecessor]
      rw [perm_fixed ℓ hi]
      rw [← perm_predecessor ℓ' k]
      exact ℓ'.perm.apply_symm_apply _
    simpa [ract, he] using h

theorem rate_real (ℓ : Labeling D γ a) (τ : I ≃ J) :
    (rate ℓ τ : ℝ) = ∏ k : Fin γ.cells.length,
      if D.A (ℓ k).1 (τ (ℓ k).1) then (count D a τ γ.cells[k] : ℝ)⁻¹ else 0 := by
  rw [rate, NNReal.coe_prod]
  apply prod_congr rfl
  intro k hk
  split_ifs <;> simp

theorem denominator_telescope (hS : ScalarEstimatesStatement)
    (hm : 0 < D.mstar) (ℓ : Labeling D γ a) (σ τ : I ≃ J)
    (c : Fin γ.cells.length → ℕ) (P : Fin γ.cells.length → Prop)
    (hb : ∀ k : Fin γ.cells.length, 0 < count D a σ γ.cells[k])
    (ht : ∀ k : Fin γ.cells.length, D.mstar ≤ count D a τ γ.cells[k])
    (hc : ∀ k : Fin γ.cells.length,
      count D a σ γ.cells[k] ≤ count D a τ γ.cells[k] + c k)
    (hP : ∀ k : Fin γ.cells.length, D.A (ℓ k).1 (τ (ℓ k).1) = true → P k) :
    (rate ℓ τ : ℝ) ≤
      Real.exp ((∑ k : Fin γ.cells.length, (c k : ℝ)) / D.mstar) *
        ∏ k : Fin γ.cells.length, (if P k then 1 else 0) / (count D a σ γ.cells[k] : ℝ) := by
  classical
  have hf (k : Fin γ.cells.length) :
      (if D.A (ℓ k).1 (τ (ℓ k).1) then (count D a τ γ.cells[k] : ℝ)⁻¹ else 0) ≤
        Real.exp ((c k : ℝ) / D.mstar) *
          ((if P k then 1 else 0) / (count D a σ γ.cells[k] : ℝ)) := by
    have hn : (0 : ℝ) < count D a σ γ.cells[k] := by exact_mod_cast hb k
    have hn' : (0 : ℝ) < count D a τ γ.cells[k] := by
      exact_mod_cast hm.trans_le (ht k)
    by_cases hA : D.A (ℓ k).1 (τ (ℓ k).1) = true
    · simp only [hA, ite_true, hP k hA]
      have hs := hS.2.1 (count D a σ γ.cells[k]) (count D a τ γ.cells[k]) D.mstar (c k)
        (hb k) hm (ht k) (hc k)
      have hx : (1 : ℝ) / count D a τ γ.cells[k] ≤
          Real.exp ((c k : ℝ) / D.mstar) / count D a σ γ.cells[k] := by
        apply (div_le_div_iff₀ hn' hn).2
        simpa using (div_le_iff₀ hn').1 hs
      simpa [div_eq_mul_inv] using hx
    · have hA' : D.A (ℓ k).1 (τ (ℓ k).1) = false := Bool.eq_false_iff.2 hA
      simp only [hA', Bool.false_eq_true, ite_false]
      positivity
  rw [rate_real]
  calc
    _ ≤ ∏ k : Fin γ.cells.length,
        Real.exp ((c k : ℝ) / D.mstar) *
          ((if P k then 1 else 0) / (count D a σ γ.cells[k] : ℝ)) := by
      apply prod_le_prod₀
      · intro k hk; positivity
      · intro k hk; exact hf k
    _ = (∏ k : Fin γ.cells.length, Real.exp ((c k : ℝ) / D.mstar)) *
        ∏ k : Fin γ.cells.length, (if P k then 1 else 0) / (count D a σ γ.cells[k] : ℝ) :=
      prod_mul_distrib
    _ = _ := by rw [← Real.exp_sum, sum_div]

theorem relaxed_first_nonneg (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) (σ : I ≃ J) :
    0 ≤ relaxedFirst D ℓ ℓ' σ := by
  unfold relaxedFirst
  apply prod_nonneg
  intro k hk
  positivity

theorem relaxed_second_nonneg (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) (σ : I ≃ J) :
    0 ≤ relaxedSecond D ℓ ℓ' σ := by
  unfold relaxedSecond
  apply prod_nonneg
  intro k hk
  positivity

end SFLean.Surgery.A6
