module

public import SFLean.Full.Torus.SurgeryBridge
public import Mathlib.Data.List.Nodup

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO027
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem inCell_unique (p : SlabParams) {v w : Cell p} {x : Torus (side p)}
    (hv : inCell p v x) (hw : inCell p w x) : v = w := by
  letI : Fact (0 < (side p).val) := ⟨(side p).property⟩
  funext c
  obtain ⟨u,hu,hxu⟩ := hv c
  obtain ⟨t,ht,hxt⟩ := hw c
  have hv0 : (0 : ℝ) ≤ (v c).val := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ (w c).val := Nat.cast_nonneg _
  have hvK : ((v c).val : ℝ) + 1 ≤ p.K.val := by exact_mod_cast (v c).isLt
  have hwK : ((w c).val : ℝ) + 1 ≤ p.K.val := by exact_mod_cast (w c).isLt
  have hru : ((v c).val : ℝ) + u ∈ Ico (-(1/2 : ℝ)) (-(1/2 : ℝ) + (side p).val) :=
    ⟨by linarith [hu.1],by change _ < -(1/2 : ℝ) + p.K.val; linarith [hu.2]⟩
  have hrt : ((w c).val : ℝ) + t ∈ Ico (-(1/2 : ℝ)) (-(1/2 : ℝ) + (side p).val) :=
    ⟨by linarith [ht.1],by change _ < -(1/2 : ℝ) + p.K.val; linarith [ht.2]⟩
  have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hru hrt).mp (hxu.symm.trans hxt)
  have hvw : (v c).val < (w c).val + 1 := by exact_mod_cast (show
      ((v c).val : ℝ) < (w c).val + 1 by linarith [hu.1,ht.2])
  have hwv : (w c).val < (v c).val + 1 := by exact_mod_cast (show
      ((w c).val : ℝ) < (v c).val + 1 by linarith [ht.1,hu.2])
  apply Fin.ext
  omega

theorem listChoice_properties (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (L : LabelList p) (hL : L ∈ listChoices p s v) :
    L.entries.Nodup ∧ ∀ i ∈ L.entries, i ∈ eligibleRows p s v := by
  unfold listChoices at hL
  split_ifs at hL
  · obtain ⟨l,hl,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hL)
    have hperm := List.perm_of_mem_permutations hl
    subst L
    refine ⟨(hperm.nodup_iff.mpr (eligibleRows p s v).nodup_toList).take,?_⟩
    intro i hi
    exact Finset.mem_toList.mp (hperm.mem_iff.mp (List.mem_of_mem_take hi))
  · have hnil : L = ⟨[]⟩ := Finset.mem_singleton.mp hL
    subst L
    simp

theorem groupRows_mem_entries (p : SlabParams) (L : Allocation p) (a : ℕ)
    (v : Cell p) {i : Row p} (hi : i ∈ groupRows p L a v) : i ∈ (L v).entries := by
  exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hi))

theorem groupRows_index (p : SlabParams) (L : Allocation p) (a : ℕ)
    (v : Cell p) (ha : 1 ≤ a) (hM : 0 < p.M) (hL : (L v).entries.Nodup)
    {i : Row p} (hi : i ∈ groupRows p L a v) :
    (L v).entries.idxOf i / p.M + 1 = a := by
  obtain ⟨j,hj,hji⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hi)
  have hjM : j < p.M := (lt_min_iff.mp hj).1
  have hjlen : j < ((L v).entries.drop ((a-1)*p.M)).length := (lt_min_iff.mp hj).2
  have hlen : (a-1)*p.M+j < (L v).entries.length := by
    simp only [List.length_drop] at hjlen
    omega
  have helem : (L v).entries[(a-1)*p.M+j] = i := by
    simpa only [List.getElem_drop] using hji
  have hidx : (L v).entries.idxOf i = (a-1)*p.M+j := by
    rw [← helem]
    exact hL.idxOf_getElem _ _
  rw [hidx, Nat.mul_comm (a-1) p.M, Nat.mul_add_div hM, Nat.div_eq_of_lt hjM]
  omega

theorem selected_entry_cell (p : SlabParams) (z : Marked p) (hz : selected p z)
    {v : Cell p} {i : Row p} (hi : i ∈ (z.2 v).entries) : inCell p v (z.1.1.1 i) :=
  (Finset.mem_filter.mp ((listChoice_properties p z.1 v (z.2 v) (hz.2 v)).2 i hi)).2.1

theorem selected_entry_anchor (p : SlabParams) (z : Marked p) (hz : selected p z)
    {v : Cell p} {i : Row p} (hi : i ∈ (z.2 v).entries) :
    anchor p (expose p z) i = v := by
  have hex : ∃ w, i ∈ (z.2 w).entries := ⟨v,hi⟩
  change (if h : ∃ w, i ∈ (z.2 w).entries then h.choose else _) = v
  rw [dif_pos hex]
  exact inCell_unique p (selected_entry_cell p z hz hex.choose_spec)
    (selected_entry_cell p z hz hi)

theorem groupRows_metadata (p : SlabParams) (z : Marked p) (hz : selected p z)
    (a : ℕ) (v : Cell p) (ha : 1 ≤ a) (hM : 0 < p.M)
    {i : Row p} (hi : i ∈ groupRows p z.2 a v) :
    i ∈ rows p (expose p z) ∧ anchor p (expose p z) i = v ∧
      groupIndex p (expose p z) i = a := by
  have hi' := groupRows_mem_entries p z.2 a v hi
  have hanchor := selected_entry_anchor p z hz hi'
  refine ⟨?_,hanchor,?_⟩
  · change i ∈ retained p z.2
    exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,List.mem_toFinset.mpr hi'⟩
  · change (z.2 (anchor p (expose p z) i)).entries.idxOf i / p.M + 1 = a
    rw [hanchor]
    exact groupRows_index p z.2 a v ha hM
      (listChoice_properties p z.1 v (z.2 v) (hz.2 v)).1 hi

end SFLean.Full.W.F2LTO027
