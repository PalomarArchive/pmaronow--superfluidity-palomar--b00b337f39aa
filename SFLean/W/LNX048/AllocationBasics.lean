module

public import SFLean.Full.NCRI.LocalNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LNX048
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem listChoices_nonempty (p : Parameters) (s : SlabSample p) (v : ActiveCell p) :
    (listChoices p s v).Nonempty := by
  unfold listChoices
  split
  · refine ⟨⟨(eligibleRows p s v.val).toList.take (p.groups*p.perCell)⟩, ?_⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨_, List.mem_permutations.mpr (List.Perm.refl _), rfl⟩)
  · exact Finset.singleton_nonempty _

theorem listLaw_probability (p : Parameters) (s : SlabSample p) (v : ActiveCell p) :
    IsProbabilityMeasure (listLaw p s v) := by
  have hc : (listChoices p s v).card ≠ 0 :=
    Finset.card_ne_zero.mpr (listChoices_nonempty p s v)
  have hc' : ((listChoices p s v).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc
  constructor
  simp [listLaw, ENNReal.inv_mul_cancel hc' (by simp)]

theorem allocationLaw_probability (p : Parameters) (s : SlabSample p) :
    IsProbabilityMeasure (allocationLaw p s) := by
  let : ∀ v : ActiveCell p, IsProbabilityMeasure (listLaw p s v) :=
    listLaw_probability p s
  unfold allocationLaw
  infer_instance

theorem allocationLaw_joint (p : Parameters) (s : SlabSample p)
    (bad : ActiveCell p → Set (LabelList p)) (T : Finset (ActiveCell p)) :
    allocationLaw p s {L | ∀ v ∈ T, L v ∈ bad v} =
      ∏ v ∈ T, listLaw p s v (bad v) := by
  let : ∀ v : ActiveCell p, IsProbabilityMeasure (listLaw p s v) :=
    listLaw_probability p s
  exact Measure.pi_pi_finset (listLaw p s) bad T

theorem allocationLaw_joint_le (p : Parameters) (s : SlabSample p)
    (bad : ActiveCell p → Set (LabelList p)) (T : Finset (ActiveCell p))
    (e : ℝ≥0∞) (hbad : ∀ v ∈ T, listLaw p s v (bad v) ≤ e) :
    allocationLaw p s {L | ∀ v ∈ T, L v ∈ bad v} ≤ e^T.card := by
  rw [allocationLaw_joint]
  calc
    _ ≤ ∏ _v ∈ T, e := Finset.prod_le_prod hbad
    _ = _ := Finset.prod_const _

theorem allocationLaw_two_groups (p : Parameters) (s : SlabSample p)
    (bad₁ bad₂ : ActiveCell p → Set (LabelList p)) (T : Finset (ActiveCell p))
    (e : ℝ≥0∞) (hbad₁ : ∀ v ∈ T, listLaw p s v (bad₁ v) ≤ e)
    (hbad₂ : ∀ v ∈ T, listLaw p s v (bad₂ v) ≤ e) :
    allocationLaw p s {L | ∀ v ∈ T, L v ∈ bad₁ v ∨ L v ∈ bad₂ v} ≤
      (e+e)^T.card := by
  apply allocationLaw_joint_le p s (fun v => bad₁ v ∪ bad₂ v) T (e+e)
  intro v hv
  exact (measure_union_le _ _).trans (add_le_add (hbad₁ v hv) (hbad₂ v hv))

theorem listChoices_entries (p : Parameters) (s : SlabSample p) (v : ActiveCell p)
    (L : LabelList p) (hL : L ∈ listChoices p s v) :
    L.entries.Nodup ∧
    (L.entries.length = p.groups*p.perCell ∨ L.entries = []) ∧
    ∀ i ∈ L.entries, i ∈ eligibleRows p s v.val := by
  unfold listChoices at hL
  split at hL
  · rename_i hn
    obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hL)
    have hperm := List.mem_permutations.mp hls
    refine ⟨(hperm.nodup_iff.mpr (Finset.nodup_toList _)).take, ?_, ?_⟩
    · left
      change (ls.take (p.groups*p.perCell)).length = _
      rw [List.length_take, hperm.length_eq, Finset.length_toList, min_eq_left hn]
    · intro i hi
      exact Finset.mem_toList.mp (hperm.mem_iff.mp (List.mem_of_mem_take hi))
  · have heq : L = ⟨[]⟩ := Finset.mem_singleton.mp hL
    subst L
    simp

theorem eligibleRows_le_starters (p : Parameters) (s : SlabSample p) (v : Cell)
    (hstart : ∀ i, pathOf p s i 0 = s.1.1 i) :
    (eligibleRows p s v).card ≤ (starters v (s.2.2 0)).card := by
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change pathOf p s i 0 ∈ cell v
  rw [hstart i]
  exact (Finset.mem_filter.mp hi).2.1

theorem useful_fraction_from_supply (p : Parameters) (hp : standing p) (H : ℝ)
    (hH : 0 < H) (hdet : deterministicSupply p.spatial H p.t.val (D p))
    (s : SlabSample p) (v : Cell) (hstart : ∀ i, pathOf p s i 0 = s.1.1 i)
    (hcert : certificate p.spatial H (D p) p.alpha p.t.val v s.2.2) :
    p.spatial.ell*D p/2 ≤
      ((eligibleLabels p.spatial (D p) p.alpha p.t.val v s.2.2).card : ℝ) ∧
    ((eligibleRows p s v).card : ℝ) ≤ H*D p ∧
    (9*p.spatial.ell/(20*H))*((eligibleRows p s v).card : ℝ) ≤
      ((usefulLabels p.spatial (D p) p.alpha p.t.val v s.2.2).card : ℝ) := by
  rcases hp with ⟨_, hspatial, _, _, _, halpha, _⟩
  obtain ⟨hcap, helig, huseful⟩ :=
    hdet (D p) le_rfl p.alpha halpha p.N v s.2.2 hcert
  have hcount : ((eligibleRows p s v).card : ℝ) ≤ H*D p := by
    exact (Nat.cast_le.mpr (eligibleRows_le_starters p s v hstart)).trans hcap
  refine ⟨helig, hcount, ?_⟩
  calc
    _ ≤ (9*p.spatial.ell/(20*H))*(H*D p) :=
      mul_le_mul_of_nonneg_left hcount (by
        have hell := hspatial.1.2.1
        positivity)
    _ = (9/20 : ℝ)*p.spatial.ell*D p := by field_simp
    _ ≤ _ := by linarith

theorem vulnerable_subset_active (p : Parameters) (mst a : ℕ) (z : Marked p) :
    vulnerable p mst a z ⊆ active p := by
  intro v hv
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
  exact w.property

theorem vulnerable_union_subset_active (p : Parameters) (mst a b : ℕ) (z : Marked p) :
    vulnerable p mst a z ∪ vulnerable p mst b z ⊆ active p :=
  Finset.union_subset (vulnerable_subset_active p mst a z)
    (vulnerable_subset_active p mst b z)

theorem vulnerable_event_empty_of_not_subset (p : Parameters) (mst a b : ℕ)
    (A : Finset Cell) (hA : ¬A ⊆ active p) :
    {z : Marked p | A ⊆ vulnerable p mst a z ∪ vulnerable p mst b z} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact hA (hz.trans (vulnerable_union_subset_active p mst a b z))

theorem vulnerable_bound_outside_active (p : Parameters) (mst a b : ℕ)
    (A : Finset Cell) (hA : ¬A ⊆ active p) (c : ℝ) :
    markedSlab p {z | A ⊆ vulnerable p mst a z ∪ vulnerable p mst b z} ≤
      ENNReal.ofReal (c^A.card) := by
  rw [vulnerable_event_empty_of_not_subset p mst a b A hA, measure_empty]
  exact zero_le

theorem threshold_bounds (q : ℝ) (M : ℕ) (hlarge : 16 ≤ q*M) :
    4 ≤ ⌊q*M/4⌋₊ ∧ (⌊q*M/4⌋₊ : ℝ)+2 < q*M/2 ∧
      (M : ℝ)/(⌊q*M/4⌋₊ : ℝ) ≤ 8/q := by
  have hx : 0 ≤ q*M/4 := by linarith
  have hlo : 4 ≤ ⌊q*M/4⌋₊ := (Nat.le_floor_iff hx).mpr (by linarith)
  have hfloor := Nat.floor_le hx
  have hnext := Nat.lt_floor_add_one (q*M/4)
  have hM : 0 < (M : ℝ) := by
    by_contra h
    have hzero : (M : ℝ) = 0 := le_antisymm (le_of_not_gt h) (Nat.cast_nonneg _)
    norm_num [hzero] at hlarge
  have hq : 0 < q := by nlinarith
  have hst : 0 < (⌊q*M/4⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊q*M/4⌋₊ by omega)
  refine ⟨hlo, by linarith, ?_⟩
  apply (div_le_div_iff₀ hst hq).mpr
  have hcast : (4 : ℝ) ≤ ⌊q*M/4⌋₊ := by exact_mod_cast hlo
  nlinarith

end SFLean.Full.W.LNX048
