module

public import SFLean.Proofs.Surgery.A7_Counting
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Powerset expansion of the shared-cell weights in Lemma 7.12. -/
noncomputable section
set_option linter.unusedSectionVars false
open Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
namespace A7
variable {I J Cell Grp : Type*}
variable [Fintype I] [DecidableEq I] [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} {a : Grp}

def firstFactor {γ γ' : Route G} (t : Finset (Fin γ.cells.length))
    (ℓ' : Labeling D γ' a) (σ : I ≃ J) (k : Fin γ.cells.length)
    (i : {i : I // D.anch i = γ.cells[k] ∧ D.grp i = a}) : ℝ :=
  if k ∈ t then (if i.1 ∈ ℓ'.selected then (count D a σ γ.cells[k] : ℝ)⁻¹ else 0)
  else if D.A i.1 (σ i.1) = true then (count D a σ γ.cells[k] : ℝ)⁻¹ else 0

def firstWeight {γ γ' : Route G} (t : Finset (Fin γ.cells.length))
    (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) (σ : I ≃ J) : ℝ :=
  ∏ k, firstFactor t ℓ' σ k (ℓ k)

def secondFactor {γ' : Route G} (S : Finset Cell) (σ : I ≃ J) (k : Fin γ'.cells.length)
    (i : {i : I // D.anch i = γ'.cells[k] ∧ D.grp i = a}) : ℝ :=
  if γ'.cells[k] ∈ S ∨ γ'.cells[predecessor γ' k] ∈ S then
    (count D a σ γ'.cells[k] : ℝ)⁻¹
  else if D.A i.1 (σ i.1) = true then (count D a σ γ'.cells[k] : ℝ)⁻¹ else 0

def secondWeight {γ' : Route G} (S : Finset Cell) (ℓ' : Labeling D γ' a) (σ : I ≃ J) : ℝ :=
  ∏ k, secondFactor S σ k (ℓ' k)

theorem first_nonneg {γ γ' : Route G} (t : Finset (Fin γ.cells.length))
    (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) (σ : I ≃ J) :
    0 ≤ firstWeight t ℓ ℓ' σ := by
  unfold firstWeight firstFactor
  exact prod_nonneg fun _ _ => by split_ifs <;> positivity

theorem second_nonneg {γ' : Route G} (S : Finset Cell) (ℓ' : Labeling D γ' a) (σ : I ≃ J) :
    0 ≤ secondWeight S ℓ' σ := by
  unfold secondWeight secondFactor
  exact prod_nonneg fun _ _ => by split_ifs <;> positivity

theorem sum_first_le {γ γ' : Route G} (hD : RowLaws D)
    (t : Finset (Fin γ.cells.length)) (ℓ' : Labeling D γ' a) (σ : I ≃ J)
    (hn : ∀ k : Fin γ.cells.length, (D.mstar : ℝ) / 2 ≤ count D a σ γ.cells[k]) :
    (∑ ℓ : Labeling D γ a, firstWeight t ℓ ℓ' σ) ≤ (2 / (D.mstar : ℝ)) ^ t.card := by
  have hm : 0 < D.mstar := by have := hD.1; omega
  have hm' : (0 : ℝ) < D.mstar := by exact_mod_cast hm
  have hp (k : Fin γ.cells.length) : 0 < count D a σ γ.cells[k] := by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (D.mstar : ℝ) / 2) (hn k)
  unfold firstWeight Labeling
  rw [← Fintype.prod_sum]
  calc
    _ ≤ ∏ k : Fin γ.cells.length, if k ∈ t then 2 / (D.mstar : ℝ) else 1 := by
      apply prod_le_prod₀
      · intro k _; exact sum_nonneg fun i _ => by unfold firstFactor; split_ifs <;> positivity
      · intro k _
        by_cases hk : k ∈ t
        · simp only [firstFactor, hk, ite_true]
          exact (sum_selected_le ℓ' σ _).trans (inv_count_le hm σ _ (hn k))
        · simp only [firstFactor, hk, ite_false]
          exact (sum_accessible σ _ (hp k)).le
    _ = _ := by rw [Fintype.prod_ite_mem]; simp [div_pow]

theorem image_subset {γ γ' : Route G} (t : Finset (Fin γ.cells.length))
    (ht : t ⊆ commonIndices γ γ') :
    t.image (fun k => γ.cells[k]) ⊆ γ'.cells.toFinset := by
  rintro v hv
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
  simpa [commonIndices] using ht hk

theorem sum_second_le {γ γ' : Route G} (hD : RowLaws D) (lam : ℝ) (hl : 1 ≤ lam)
    (hM : (D.M : ℝ) ≤ lam * D.mstar) (t : Finset (Fin γ.cells.length))
    (ht : t ⊆ commonIndices γ γ') (σ : I ≃ J)
    (hn : ∀ k : Fin γ'.cells.length, (D.mstar : ℝ) / 2 ≤ count D a σ γ'.cells[k]) :
    (∑ ℓ' : Labeling D γ' a, secondWeight (t.image (fun k => γ.cells[k])) ℓ' σ) ≤
      (2 * lam) ^ (2 * t.card) := by
  let S := t.image (fun k => γ.cells[k])
  have hS : S ⊆ γ'.cells.toFinset := image_subset t ht
  have hc : S.card = t.card := card_image_of_injective _ (cell_injective γ)
  have hm' : (0 : ℝ) < D.mstar := by have := hD.1; exact_mod_cast (by omega : 0 < D.mstar)
  have hp (k : Fin γ'.cells.length) : 0 < count D a σ γ'.cells[k] := by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (D.mstar : ℝ) / 2) (hn k)
  unfold secondWeight Labeling
  rw [← Fintype.prod_sum]
  calc
    _ ≤ ∏ k : Fin γ'.cells.length,
        (if γ'.cells[k] ∈ S then 2 * lam else 1) *
          (if γ'.cells[predecessor γ' k] ∈ S then 2 * lam else 1) := by
      apply prod_le_prod₀
      · intro k _; exact sum_nonneg fun i _ => by unfold secondFactor; split_ifs <;> positivity
      · intro k _
        by_cases h1 : γ'.cells[k] ∈ S <;> by_cases h2 : γ'.cells[predecessor γ' k] ∈ S
        · simp only [secondFactor, S, h1, h2, or_self, ite_true]
          exact (sum_free_le hD lam hM σ _ (hn k)).trans (by nlinarith)
        · simpa only [secondFactor, S, h1, h2, or_false, ite_true, ite_false, mul_one] using
            sum_free_le hD lam hM σ _ (hn k)
        · simpa only [secondFactor, S, h1, h2, false_or, ite_true, ite_false, one_mul] using
            sum_free_le hD lam hM σ _ (hn k)
        · simp only [secondFactor, S, h1, h2, or_self, ite_false, one_mul]
          exact (sum_accessible σ _ (hp k)).le
    _ = _ := by
      rw [prod_mul_distrib]
      have he : (∏ k : Fin γ'.cells.length,
          if γ'.cells[predecessor γ' k] ∈ S then 2 * lam else 1) =
          ∏ k : Fin γ'.cells.length, if γ'.cells[k] ∈ S then 2 * lam else 1 :=
        (predecessor_bijective γ').prod_comp (fun k => if γ'.cells[k] ∈ S then 2 * lam else 1)
      rw [he, prod_cell_flags γ' S hS, hc, two_mul t.card, pow_add]

theorem weights_at_shared {γ γ' : Route G} (ℓ : Labeling D γ a)
    (ℓ' : Labeling D γ' a) (σ : I ≃ J) :
    relaxedFirst D ℓ ℓ' σ * relaxedSecond D ℓ ℓ' σ =
      firstWeight (sharedIndices ℓ ℓ') ℓ ℓ' σ *
        secondWeight ((sharedIndices ℓ ℓ').image (fun k => γ.cells[k])) ℓ' σ := by
  congr 1
  · unfold relaxedFirst firstWeight
    apply prod_congr rfl
    intro k _
    simp only [shared_mem]
    by_cases hk : k ∈ sharedIndices ℓ ℓ'
    · have hi : (ℓ k).1 ∈ ℓ'.selected := by simpa [sharedIndices] using hk
      simp [firstFactor, hk, hi]
    · by_cases hA : D.A (ℓ k).1 (σ (ℓ k).1) = true <;> simp [firstFactor, hk, hA]
  · rw [shared_image]
    unfold relaxedSecond secondWeight
    apply prod_congr rfl
    intro k _
    by_cases h : γ'.cells[k] ∈ sharedCells D ℓ ℓ' ∨
        γ'.cells[predecessor γ' k] ∈ sharedCells D ℓ ℓ'
    · simp only [Fin.getElem_fin] at h
      simp [secondFactor, ← or_assoc, h]
    · have h1 := not_or.1 h
      simp only [Fin.getElem_fin] at h h1
      by_cases hA : D.A (ℓ' k).1 (σ (ℓ' k).1) = true <;>
        simp [secondFactor, h, h1.1, h1.2, hA]

theorem sum_weight_le {γ γ' : Route G} (hD : RowLaws D) (Gcost lam : ℝ)
    (hG : 0 ≤ Gcost) (hl : 1 ≤ lam) (hM : (D.M : ℝ) ≤ lam * D.mstar)
    (σ : I ≃ J)
    (hn : ∀ v ∈ γ.cells.toFinset ∪ γ'.cells.toFinset,
      (D.mstar : ℝ) / 2 ≤ count D a σ v) :
    (∑ ℓ : Labeling D γ a, ∑ ℓ' : Labeling D γ' a,
      Gcost ^ (sharedCells D ℓ ℓ').card * relaxedFirst D ℓ ℓ' σ * relaxedSecond D ℓ ℓ' σ) ≤
      (1 + 8 * Gcost * lam ^ 2 / D.mstar) ^ (commonIndices γ γ').card := by
  have hn1 (k : Fin γ.cells.length) := hn γ.cells[k]
    (mem_union_left _ (by simp))
  have hn2 (k : Fin γ'.cells.length) := hn γ'.cells[k]
    (mem_union_right _ (by simp))
  let U := fun (t : Finset (Fin γ.cells.length)) (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) =>
    Gcost ^ t.card * firstWeight t ℓ ℓ' σ * secondWeight (t.image (fun k => γ.cells[k])) ℓ' σ
  have hU t ℓ ℓ' : 0 ≤ U t ℓ ℓ' :=
    mul_nonneg (mul_nonneg (pow_nonneg hG _) (first_nonneg t ℓ ℓ' σ)) (second_nonneg _ ℓ' σ)
  calc
    _ ≤ ∑ ℓ : Labeling D γ a, ∑ ℓ' : Labeling D γ' a,
        ∑ t ∈ (commonIndices γ γ').powerset, U t ℓ ℓ' := by
      apply sum_le_sum
      intro ℓ _
      apply sum_le_sum
      intro ℓ' _
      rw [mul_assoc, weights_at_shared, ← mul_assoc, shared_card]
      exact single_le_sum (fun t _ => hU t ℓ ℓ') (mem_powerset.2 (shared_subset ℓ ℓ'))
    _ = ∑ t ∈ (commonIndices γ γ').powerset, ∑ ℓ' : Labeling D γ' a,
        ∑ ℓ : Labeling D γ a, U t ℓ ℓ' := by
      calc
        _ = ∑ ℓ : Labeling D γ a, ∑ t ∈ (commonIndices γ γ').powerset,
            ∑ ℓ' : Labeling D γ' a, U t ℓ ℓ' := by
          apply sum_congr rfl
          intro ℓ _
          exact sum_comm
        _ = ∑ t ∈ (commonIndices γ γ').powerset, ∑ ℓ : Labeling D γ a,
            ∑ ℓ' : Labeling D γ' a, U t ℓ ℓ' := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro t _
          exact sum_comm
    _ ≤ ∑ t ∈ (commonIndices γ γ').powerset,
        (8 * Gcost * lam ^ 2 / (D.mstar : ℝ)) ^ t.card := by
      apply sum_le_sum
      intro t ht
      have ht' := mem_powerset.1 ht
      calc
        _ ≤ Gcost ^ t.card * (2 / (D.mstar : ℝ)) ^ t.card *
            (∑ ℓ' : Labeling D γ' a, secondWeight (t.image (fun k => γ.cells[k])) ℓ' σ) := by
          rw [mul_sum]
          apply sum_le_sum
          intro ℓ' _
          dsimp [U]
          rw [← sum_mul, ← mul_sum]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_first_le hD t ℓ' σ hn1) (pow_nonneg hG _))
            (second_nonneg _ ℓ' σ)
        _ ≤ Gcost ^ t.card * (2 / (D.mstar : ℝ)) ^ t.card * (2 * lam) ^ (2 * t.card) :=
          mul_le_mul_of_nonneg_left (sum_second_le hD lam hl hM t ht' σ hn2) (by positivity)
        _ = _ := by rw [pow_mul, ← mul_pow, ← mul_pow]; congr 1; ring
    _ = _ := by rw [← prod_const, prod_one_add]; simp [div_pow]

end A7
end SFLean.Surgery
