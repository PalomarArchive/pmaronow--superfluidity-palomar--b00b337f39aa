module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Finite cell sums used in the powerset proof of Lemma 7.12. -/
noncomputable section
set_option linter.unusedSectionVars false
open Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
namespace A7
variable {I J Cell Grp : Type*}
variable [Fintype I] [DecidableEq I] [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} {a : Grp}

theorem cell_injective (γ : Route G) :
    Function.Injective (fun k : Fin γ.cells.length => γ.cells[k]) := by
  intro k j h
  exact Fin.ext ((List.Nodup.getElem_inj_iff γ.nodup).1 h)

theorem mem_selected {γ : Route G} (ℓ : Labeling D γ a) (i : I) :
    i ∈ ℓ.selected ↔ ∃ k, (ℓ k).1 = i := by
  simp [Labeling.selected, Labeling.rows, List.mem_ofFn, eq_comm]

theorem selected_cell {γ : Route G} (ℓ : Labeling D γ a) {i : I}
    (hi : i ∈ ℓ.selected) : D.anch i ∈ γ.cells := by
  obtain ⟨k, rfl⟩ := (mem_selected ℓ i).1 hi
  rw [(ℓ k).2.1]
  exact List.getElem_mem _

theorem selected_unique {γ : Route G} (ℓ : Labeling D γ a) {i j : I}
    (hi : i ∈ ℓ.selected) (hj : j ∈ ℓ.selected) (h : D.anch i = D.anch j) : i = j := by
  obtain ⟨k, rfl⟩ := (mem_selected ℓ i).1 hi
  obtain ⟨l, rfl⟩ := (mem_selected ℓ j).1 hj
  have hkl := cell_injective γ ((ℓ k).2.1.symm.trans (h.trans (ℓ l).2.1))
  rw [hkl]

def sharedIndices {γ γ' : Route G} (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) :
    Finset (Fin γ.cells.length) := {k | (ℓ k).1 ∈ ℓ'.selected}

def commonIndices (γ γ' : Route G) : Finset (Fin γ.cells.length) :=
  {k | γ.cells[k] ∈ γ'.cells}

theorem shared_image {γ γ' : Route G} (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) :
    (sharedIndices ℓ ℓ').image (fun k => γ.cells[k]) = sharedCells D ℓ ℓ' := by
  ext v
  simp only [mem_image, sharedCells, mem_inter]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(ℓ k).1, ⟨(mem_selected ℓ _).2 ⟨k, rfl⟩, by simpa [sharedIndices] using hk⟩,
      (ℓ k).2.1⟩
  · rintro ⟨i, ⟨hi, hi'⟩, rfl⟩
    obtain ⟨k, rfl⟩ := (mem_selected ℓ i).1 hi
    exact ⟨k, by simpa [sharedIndices] using hi', (ℓ k).2.1.symm⟩

theorem shared_card {γ γ' : Route G} (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) :
    (sharedCells D ℓ ℓ').card = (sharedIndices ℓ ℓ').card := by
  rw [← shared_image]
  exact card_image_of_injective _ (cell_injective γ)

theorem shared_mem {γ γ' : Route G} (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a)
    (k : Fin γ.cells.length) :
    γ.cells[k] ∈ sharedCells D ℓ ℓ' ↔ k ∈ sharedIndices ℓ ℓ' := by
  rw [← shared_image]
  exact mem_image.trans ⟨fun ⟨j, hj, h⟩ => (cell_injective γ h) ▸ hj,
    fun hk => ⟨k, hk, rfl⟩⟩

theorem shared_subset {γ γ' : Route G} (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) :
    sharedIndices ℓ ℓ' ⊆ commonIndices γ γ' := by
  intro k hk
  have h := selected_cell ℓ' (by simpa [sharedIndices] using hk)
  simpa [commonIndices, (ℓ k).2.1] using h

theorem prod_cells (γ : Route G) (f : Cell → ℝ) :
    (∏ k : Fin γ.cells.length, f γ.cells[k]) = ∏ v ∈ γ.cells.toFinset, f v := by
  apply prod_bij (fun k _ => γ.cells[k])
  · intro k _; simpa using List.getElem_mem (l := γ.cells) k.isLt
  · intro k _ j _ h; exact cell_injective γ h
  · intro v hv
    obtain ⟨k, hk, h⟩ := List.getElem_of_mem (List.mem_toFinset.1 hv)
    exact ⟨⟨k, hk⟩, mem_univ _, h⟩
  · intro k _; rfl

theorem prod_cell_flags (γ : Route G) (S : Finset Cell) (hS : S ⊆ γ.cells.toFinset)
    (z : ℝ) : (∏ k : Fin γ.cells.length, if γ.cells[k] ∈ S then z else 1) = z ^ S.card := by
  rw [prod_cells γ (fun v => if v ∈ S then z else 1), ← prod_filter]
  have : γ.cells.toFinset.filter (· ∈ S) = S := by
    ext v
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun h => hS h)
  rw [this, prod_const]

theorem predecessor_bijective (γ : Route G) : Function.Bijective (predecessor γ) := by
  have hp : 0 < γ.cells.length := by have := γ.three_le; omega
  have hv (k : Fin γ.cells.length) : (predecessor γ k).val =
      if k.val = 0 then γ.cells.length - 1 else k.val - 1 := by
    dsimp [predecessor]
    split_ifs with h
    · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
    · have he : k.val + γ.cells.length - 1 = (k.val - 1) + γ.cells.length := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  apply Finite.injective_iff_bijective.1
  intro k l h
  have he := congrArg Fin.val h
  rw [hv, hv] at he
  apply Fin.ext
  split_ifs at he <;> omega

theorem sum_accessible (σ : I ≃ J) (v : Cell) (hn : 0 < count D a σ v) :
    (∑ i : {i : I // D.anch i = v ∧ D.grp i = a},
      if D.A i.1 (σ i.1) = true then (count D a σ v : ℝ)⁻¹ else 0) = 1 := by
  have hc : (count D a σ v : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcard : #({i : {i : I // D.anch i = v ∧ D.grp i = a} |
      D.A i.1 (σ i.1) = true} : Finset _) = count D a σ v := by
    unfold count
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply,
      Subtype.exists, exists_and_right, exists_eq_right]
    tauto
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, hcard]
  exact mul_inv_cancel₀ hc

theorem card_rows (v : Cell) :
    Fintype.card {i : I // D.anch i = v ∧ D.grp i = a} = (cellRows D a v).card := by
  simp [cellRows, Fintype.card_subtype]

theorem inv_count_le (hm : 0 < D.mstar) (σ : I ≃ J) (v : Cell)
    (hn : (D.mstar : ℝ) / 2 ≤ count D a σ v) :
    (count D a σ v : ℝ)⁻¹ ≤ 2 / D.mstar := by
  have hm' : (0 : ℝ) < D.mstar := by exact_mod_cast hm
  have hn' : (0 : ℝ) < count D a σ v := lt_of_lt_of_le (by positivity) hn
  rw [← one_div]
  apply (div_le_div_iff₀ hn' hm').2
  nlinarith

theorem sum_free_le (hD : RowLaws D) (lam : ℝ) (hlam : (D.M : ℝ) ≤ lam * D.mstar)
    (σ : I ≃ J) (v : Cell) (hn : (D.mstar : ℝ) / 2 ≤ count D a σ v) :
    (∑ _i : {i : I // D.anch i = v ∧ D.grp i = a}, (count D a σ v : ℝ)⁻¹) ≤ 2 * lam := by
  have hm : 0 < D.mstar := by have := hD.1; omega
  have hm' : (0 : ℝ) < D.mstar := by exact_mod_cast hm
  rw [sum_const, nsmul_eq_mul, ← Fintype.card, card_rows]
  calc
    ((cellRows D a v).card : ℝ) * (count D a σ v : ℝ)⁻¹ ≤ D.M * (2 / D.mstar) :=
      mul_le_mul (by exact_mod_cast hD.2.2 a v) (inv_count_le hm σ v hn)
        (by positivity) (by positivity)
    _ ≤ 2 * lam := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hm').2
      nlinarith

theorem sum_selected_le {γ' : Route G} (ℓ' : Labeling D γ' a) (σ : I ≃ J) (v : Cell) :
    (∑ i : {i : I // D.anch i = v ∧ D.grp i = a},
      if i.1 ∈ ℓ'.selected then (count D a σ v : ℝ)⁻¹ else 0) ≤
      (count D a σ v : ℝ)⁻¹ := by
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hc : #({i : {i : I // D.anch i = v ∧ D.grp i = a} |
      i.1 ∈ ℓ'.selected} : Finset _) ≤ 1 := by
    apply card_le_one.2
    intro i hi j hj
    apply Subtype.ext
    exact selected_unique ℓ' (mem_filter.1 hi).2 (mem_filter.1 hj).2
      (i.2.1.trans j.2.1.symm)
  have hc' : ((#({i : {i : I // D.anch i = v ∧ D.grp i = a} |
      i.1 ∈ ℓ'.selected} : Finset _)) : ℝ) ≤ 1 := by exact_mod_cast hc
  simpa using mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (count D a σ v : ℝ)⁻¹)

theorem common_card_le (hG : GeomLaws G) (R : ℕ) (γ γ' : Route G) :
    (commonIndices γ γ').card ≤ JR R (some γ) (some γ') := by
  have himage : (commonIndices γ γ').image (fun k => γ.cells[k]) =
      γ.cells.toFinset.filter (fun v => v ∈ γ'.cells) := by
    ext v
    simp only [mem_image, mem_filter, List.mem_toFinset, commonIndices, mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨List.getElem_mem _, hk⟩
    · rintro ⟨hv, hv'⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      exact ⟨⟨k, hk⟩, hv', rfl⟩
  have hlist (p : List Cell) :
      (p.filter (fun v => v ∈ γ'.cells)).length ≤ encounter G R p γ'.cells := by
    induction p with
    | nil => simp [encounter]
    | cons v p ih =>
      simp only [encounter, List.flatMap_cons, List.length_append] at *
      by_cases hv : v ∈ γ'.cells
      · have hp : 0 < (γ'.cells.filter (fun w => G.dist v w ≤ R)).length := by
          apply List.length_pos_iff.2
          intro he
          have hv' : v ∈ γ'.cells.filter (fun w => G.dist v w ≤ R) := by
            simp [hv, hG.1 v]
          simpa [he] using hv'
        simpa [List.filter_cons, hv] using (by omega :
          (p.filter (fun v => v ∈ γ'.cells)).length + 1 ≤
            (γ'.cells.filter (fun w => G.dist v w ≤ R)).length +
              (p.flatMap (fun v => γ'.cells.filter (fun w => G.dist v w ≤ R))).length)
      · simpa [List.filter_cons, hv] using Nat.le_add_left_of_le ih
  rw [← card_image_of_injective (commonIndices γ γ') (cell_injective γ), himage,
    List.filter_toFinset, List.toFinset_card_of_nodup (γ.nodup.filter _)]
  simpa [JR] using hlist γ.cells

end A7
end SFLean.Surgery
