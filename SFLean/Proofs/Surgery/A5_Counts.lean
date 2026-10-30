module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-!
# Count and field changes for Lemma 7.11

Source: `06-surgery.tex`, Lemma 7.11 (`lem:surgery-fields`).
Only changed rows can alter a cell's accessible-row count.
-/
noncomputable section
open Finset
open scoped Classical
namespace SFLean.Surgery
variable {I J Cell Grp : Type*}
variable [Fintype I] [DecidableEq I] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp]
variable {D : RowData I J Cell Grp}

lemma a5_count_le_add_changes (a : Grp) (σ τ : I ≃ J) (v : Cell) :
    count D a τ v ≤ count D a σ v + #{i | D.anch i = v ∧ τ i ≠ σ i} := by
  unfold count
  calc
    _ ≤ #(({i | D.anch i = v ∧ D.grp i = a ∧ D.A i (σ i) = true} : Finset I) ∪
        ({i | D.anch i = v ∧ τ i ≠ σ i} : Finset I)) := by
      apply card_le_card
      intro i hi
      simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
      by_cases heq : τ i = σ i
      · exact Or.inl ⟨hi.1, hi.2.1, by simpa [heq] using hi.2.2⟩
      · exact Or.inr ⟨hi.1, heq⟩
    _ ≤ _ := card_union_le _ _

lemma a5_count_change_bound (a : Grp) (σ τ : I ≃ J)
    (hchange : ∀ v, #{i | D.anch i = v ∧ τ i ≠ σ i} ≤ 2) (v : Cell) :
    |(count D a τ v : ℤ) - (count D a σ v : ℤ)| ≤ 2 := by
  have hforward := a5_count_le_add_changes (D := D) a σ τ v
  have hbackward := a5_count_le_add_changes (D := D) a τ σ v
  have hbudget := hchange v
  have hbudget' : #{i | D.anch i = v ∧ σ i ≠ τ i} ≤ 2 := by
    simpa only [ne_comm] using hbudget
  rw [abs_le]
  constructor <;> omega

lemma a5_bad_subset_vuln (a : Grp) (σ τ : I ≃ J)
    (hcount : ∀ v, |(count D a τ v : ℤ) - (count D a σ v : ℤ)| ≤ 2) :
    bad D a τ ⊆ vuln D a σ := by
  intro v hv
  obtain ⟨hv, hlt⟩ := mem_filter.1 hv
  apply mem_filter.2
  refine ⟨hv, ?_⟩
  have hbound := (abs_le.mp (hcount v)).1
  omega

lemma a5_count_eq_of_fixed (a : Grp) (σ τ : I ≃ J) (v : Cell)
    (hfixed : ∀ i, D.anch i = v → τ i = σ i) : count D a τ v = count D a σ v := by
  unfold count
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hv, ha, hA⟩
    exact ⟨hv, ha, by simpa [hfixed i hv] using hA⟩
  · rintro ⟨hv, ha, hA⟩
    exact ⟨hv, ha, by simpa [hfixed i hv] using hA⟩

lemma a5_bad_symmDiff_subset (a : Grp) (σ τ : I ≃ J) (S : Set Cell)
    (hchanged : ∀ i, τ i ≠ σ i → D.anch i ∈ S) :
    (↑(symmDiff (bad D a τ) (bad D a σ)) : Set Cell) ⊆ S := by
  intro v hv
  by_contra hvS
  have hcount : count D a τ v = count D a σ v := by
    apply a5_count_eq_of_fixed
    intro i hi
    by_contra hne
    exact hvS (hi ▸ hchanged i hne)
  have hmem : v ∈ bad D a τ ↔ v ∈ bad D a σ := by simp [bad, hcount]
  rcases mem_symmDiff.1 hv with h | h
  · exact h.2 (hmem.mp h.1)
  · exact h.2 (hmem.mpr h.1)

end SFLean.Surgery
