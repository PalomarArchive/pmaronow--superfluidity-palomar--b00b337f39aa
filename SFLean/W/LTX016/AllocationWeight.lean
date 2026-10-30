module

public import SFLean.Full.Torus.Exposure

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Classical

namespace SFLean.Full.W.LTX016

open SFLean.Full.Torus

lemma list_entry_eligible (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (L : LabelList p) (hL : L ∈ listChoices p s v) (i : Row p)
    (hi : i ∈ L.entries) : eligible p s i := by
  classical
  unfold listChoices at hL
  split_ifs at hL with hsize
  · rcases List.mem_map.mp (List.mem_toFinset.mp hL) with ⟨l, hl, hL⟩
    subst L
    have hil : i ∈ l := List.mem_of_mem_take hi
    have hie : i ∈ (eligibleRows p s v).toList :=
      (List.perm_of_mem_permutations hl).mem_iff.mp hil
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hie)).2.2
  · have hnil : L = ⟨[]⟩ := Finset.mem_singleton.mp hL
    subst L
    exact False.elim (List.not_mem_nil hi)

lemma selected_retained_eligible (p : SlabParams) (z : Marked p)
    (hz : selected p z) (i : Row p) (hi : i ∈ rows p (expose p z)) :
    eligible p z.1 i := by
  classical
  change i ∈ retained p z.2 at hi
  rcases Finset.mem_biUnion.mp hi with ⟨v, _, hiv⟩
  exact list_entry_eligible p z.1 v (z.2 v) (hz.2 v) i (List.mem_toFinset.mp hiv)

theorem AllocationWeightInvariantStatement_holds :
    SFLean.Full.Torus.AllocationWeightInvariantStatement := by
  intro hret hfrozen p hp z hz π hπ ω hω hf v
  have helig : ∀ i, eligible p (reconstruct p (expose p z) π ω).1 i ↔
      eligible p z.1 i := by
    intro i
    by_cases hi : i ∈ rows p (expose p z)
    · exact iff_of_true
        (hret p hp (expose p z) ⟨z, hz, rfl⟩ π hπ ω hω hf i hi)
        (selected_retained_eligible p z hz i hi)
    · exact hfrozen p hp z hz π hπ ω hf i hi
  have hrows : eligibleRows p (reconstruct p (expose p z) π ω).1 v =
      eligibleRows p z.1 v := by
    ext i
    simp only [eligibleRows, Finset.mem_filter, Finset.mem_univ, true_and]
    change (inCell p v (z.1.1.1 i) ∧
        eligible p (reconstruct p (expose p z) π ω).1 i) ↔
      (inCell p v (z.1.1.1 i) ∧ eligible p z.1 i)
    exact and_congr_right (fun _ => helig i)
  unfold listChoices
  rw [hrows]

lemma listLaw_eq_of_listChoices_eq (p : SlabParams) (s s' : SlabSample p)
    (v : Cell p) (h : listChoices p s v = listChoices p s' v) :
    listLaw p s v = listLaw p s' v := by
  unfold listLaw
  rw [h]

lemma allocationLaw_eq_of_listChoices_eq (p : SlabParams) (s s' : SlabSample p)
    (h : ∀ v, listChoices p s v = listChoices p s' v) :
    allocationLaw p s = allocationLaw p s' := by
  unfold allocationLaw
  congr 1
  funext v
  exact listLaw_eq_of_listChoices_eq p s s' v (h v)

end SFLean.Full.W.LTX016
