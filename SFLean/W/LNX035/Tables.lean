module

public import SFLean.Full.NCRI.LocalNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LNX035
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem cell_unique {v w : Cell} {x : R3} (hv : x ∈ cell v) (hw : x ∈ cell w) :
    v = w := by
  funext c
  have hvw : (v c : ℝ) < (w c : ℝ) + 1 := by
    linarith [(hv c).1, (hw c).2]
  have hwv : (w c : ℝ) < (v c : ℝ) + 1 := by
    linarith [(hw c).1, (hv c).2]
  have h₁ : v c < w c + 1 := by exact_mod_cast hvw
  have h₂ : w c < v c + 1 := by exact_mod_cast hwv
  exact le_antisymm (Int.lt_add_one_iff.mp h₁) (Int.lt_add_one_iff.mp h₂)

theorem chosen_list {p : Parameters} {s : SlabSample p} {v : ActiveCell p}
    {L : LabelList p} (hL : L ∈ listChoices p s v) :
    L.entries.Nodup ∧
    (L.entries.length = p.groups * p.perCell ∨ L.entries = []) ∧
    ∀ i ∈ L.entries, s.1.1 i ∈ cell v.val ∧ eligible p s i := by
  unfold listChoices at hL
  split_ifs at hL with h
  · obtain ⟨l, hl, hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hL)
    subst L
    have hperm := List.mem_permutations.mp hl
    have hn : l.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
    refine ⟨hn.take, Or.inl ?_, ?_⟩
    · simpa [List.length_take, hperm.length_eq] using Nat.min_eq_left h
    · intro i hi
      have hm : i ∈ eligibleRows p s v.val := by
        simpa using hperm.mem_iff.mp (List.mem_of_mem_take hi)
      exact (Finset.mem_filter.mp hm).2
  · have hEq : L = ⟨[]⟩ := Finset.mem_singleton.mp hL
    subst L
    simp

theorem retained_witness {p : Parameters} {L : Allocation p} {i : Row p}
    (hi : i ∈ retained p L) : ∃ v, i ∈ (L v).entries := by
  simpa only [retained, Finset.mem_biUnion, Finset.mem_univ, true_and,
    List.mem_toFinset] using hi

theorem selected_retained_eligible {p : Parameters} {z : Marked p}
    (hz : selected p z) {i : Row p} (hi : i ∈ retained p z.2) : eligible p z.1 i := by
  obtain ⟨v, hv⟩ := retained_witness hi
  exact (chosen_list (hz.2.2 v)).2.2 i hv |>.2

theorem selected_tables {p : Parameters} {z : Marked p} (hz : selected p z) :
    validTables p (expose p z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    exact ⟨(chosen_list (hz.2.2 v)).1, (chosen_list (hz.2.2 v)).2.1⟩
  · intro v w hvw
    apply Finset.disjoint_left.mpr
    intro i hiv hiw
    have hvi := (chosen_list (hz.2.2 v)).2.2 i (List.mem_toFinset.mp hiv)
    have hwi := (chosen_list (hz.2.2 w)).2.2 i (List.mem_toFinset.mp hiw)
    exact hvw (Subtype.ext (cell_unique hvi.1 hwi.1))
  · intro i hi
    have hex : ∃ v : ActiveCell p, i ∈ (z.2 v).entries := retained_witness hi
    have hv := hex.choose_spec
    have hcell := ((chosen_list (hz.2.2 hex.choose)).2.2 i hv).1
    change z.1.1.1 i ∈ cell (anchor p (expose p z) i) ∧
      anchor p (expose p z) i ∈ active p
    dsimp only [anchor, expose]
    rw [dite_eq_left hex]
    exact ⟨hcell, hex.choose.property⟩

theorem selected_separated {p : Parameters} {z : Marked p} (hz : selected p z) :
    separated p (expose p z) := by
  constructor
  · intro i hi
    exact (selected_retained_eligible hz hi).1
  · intro j hj
    let π : Equiv.Perm (Row p) := Equiv.ofBijective _ z.1.2.1.property
    let i := π.symm j
    have heq : z.1.2.1.val i = j := π.apply_symm_apply j
    have hi : i ∈ retained p z.2 := by
      by_contra h
      have hj' := (Finset.mem_filter.mp hj).2 i (pathOf p z.1 i)
      apply hj'
      simp only [expose, ite_eq_right h, heq]
    simpa only [expose, heq] using (selected_retained_eligible hz hi).2.1

theorem TablesStatement_holds : SFLean.Full.NCRI.Local.TablesStatement := by
  intro p _ E hE
  obtain ⟨z, hz, rfl⟩ := hE
  exact ⟨selected_tables hz, selected_separated hz⟩

end SFLean.Full.W.LNX035
