module

public import SFLean.Full.Routes.RouterNodes

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW070
open SFLean.Full.Routes

theorem component_self {K : ℕ} {r : ℕ} {B : Set (Cell K)} {x : Cell K}
    (hx : x ∈ B) : x ∈ component r B x := ⟨hx, hx, .refl⟩

theorem component_subset {K : ℕ} {r : ℕ} {B : Set (Cell K)} {x : Cell K} :
    component r B x ⊆ B := fun _ h => h.2.1

theorem atCell_eq_getElem {K : ℕ} (W : List (Cell K)) {i : ℕ} (hi : i < W.length) :
    atCell W i = W[i] := by simp [atCell, List.getElem?_eq_getElem hi]

def badVisits (B : Set Vertex) (W : List Vertex) : ℕ :=
  (W.filter fun x => x ∈ B).length

theorem badVisits_le (B : Set Vertex) (W : List Vertex) : badVisits B W ≤ W.length :=
  List.length_filter_le _ _

theorem badVisits_eq_zero_iff (B : Set Vertex) (W : List Vertex) :
    badVisits B W = 0 ↔ cells W ⊆ Bᶜ := by
  simp only [badVisits, List.length_eq_zero_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true, decide_eq_false_iff_not, cells, Set.subset_def, Set.mem_setOf_eq,
    Set.mem_compl_iff]

theorem badVisits_append (B : Set Vertex) (V W : List Vertex) :
    badVisits B (V ++ W) = badVisits B V + badVisits B W := by
  simp [badVisits, List.filter_append]

theorem badVisits_drop_le (B : Set Vertex) (W : List Vertex) {i j : ℕ} (h : i ≤ j) :
    badVisits B (W.drop j) ≤ badVisits B (W.drop i) := by
  exact ((List.drop_sublist_drop_left W h).filter _).length_le

theorem badIndices_nil_iff (B : Set Vertex) (W : List Vertex) :
    badIndices B W = [] ↔ cells W ⊆ Bᶜ := by
  rw [badIndices, List.filter_eq_nil_iff]
  simp only [List.mem_range, Bool.not_eq_true, decide_eq_false_iff_not]
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact h i hi ∘ (atCell_eq_getElem W hi ▸ ·)
  · intro h i hi
    rw [atCell_eq_getElem W hi]
    exact h (List.getElem_mem hi)

theorem first_bad {B : Set Vertex} {W : List Vertex} {k : ℕ} {ks : List ℕ}
    (h : badIndices B W = k :: ks) :
    k < W.length ∧ atCell W k ∈ B ∧
      ∀ i, i < W.length → atCell W i ∈ B → k ≤ i := by
  have hk : k ∈ badIndices B W := by rw [h]; exact List.mem_cons_self
  have hkm := List.mem_filter.mp hk
  refine ⟨List.mem_range.mp hkm.1, of_decide_eq_true hkm.2, ?_⟩
  intro i hi hBi
  have him : i ∈ badIndices B W := List.mem_filter.mpr
    ⟨List.mem_range.mpr hi, by simpa using hBi⟩
  have hsort : (badIndices B W).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  rw [h] at him hsort
  rcases List.mem_cons.mp him with rfl | him
  · exact le_rfl
  · exact le_of_lt (List.rel_of_pairwise_cons hsort him)

theorem take_before_first_bad {B : Set Vertex} {W : List Vertex} {k n : ℕ}
    {ks : List ℕ} (h : badIndices B W = k :: ks) (hn : n ≤ k) :
    cells (W.take n) ⊆ Bᶜ := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hiW : i < W.length := lt_of_lt_of_le hi (List.length_take_le' ..)
  rw [List.getElem_take]
  intro hB
  have hki := (first_bad h).2.2 i hiW (by rwa [atCell_eq_getElem W hiW])
  have hin : i < n := lt_of_lt_of_le hi (List.length_take_le ..)
  omega

theorem last_component_index {B : Set Vertex} {W : List Vertex} {k : ℕ}
    {ks : List ℕ} (h : badIndices B W = k :: ks) :
    let C := component 1 B (atCell W k)
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    k ≤ j ∧ j < W.length ∧ atCell W j ∈ C := by
  let C := component 1 B (atCell W k)
  let L := (List.range W.length).filter fun l => atCell W l ∈ C
  have hk := first_bad h
  have hkm : k ∈ L := List.mem_filter.mpr
    ⟨List.mem_range.mpr hk.1, by simpa using component_self hk.2.1⟩
  have hL : L ≠ [] := List.ne_nil_of_mem hkm
  have hm : L.getLast?.getD k ∈ L := by
    rw [List.getLast?_eq_some_getLast hL]
    exact List.getLast_mem hL
  have hj := List.mem_filter.mp hm
  have hjlen := List.mem_range.mp hj.1
  have hjC : atCell W (L.getLast?.getD k) ∈ C := of_decide_eq_true hj.2
  exact ⟨hk.2.2 _ hjlen (component_subset hjC), hjlen, hjC⟩

theorem badVisits_drop_strict {B : Set Vertex} {W : List Vertex} {k j : ℕ}
    (hk : k < W.length) (hB : atCell W k ∈ B) (hkj : k < j) :
    badVisits B (W.drop j) < badVisits B W := by
  have htail : badVisits B (W.drop (k+1)) < badVisits B W := by
    have hs := List.take_append_drop (k+1) W
    rw [List.take_succ_eq_append_getElem hk] at hs
    have he := congrArg (badVisits B) hs
    rw [badVisits_append, badVisits_append] at he
    have hb : badVisits B [W[k]] = 1 := by
      have hx : W[k] ∈ B := by rwa [atCell_eq_getElem W hk] at hB
      simp [badVisits, hx]
    rw [hb] at he
    omega
  exact lt_of_le_of_lt (badVisits_drop_le B W (by omega)) htail

theorem spliceStep_badVisits_strict {B : Set Vertex} {W : List Vertex}
    {k : ℕ} {ks : List ℕ} (h : badIndices B W = k :: ks)
    (hgood :
      let C := component 1 B (atCell W k)
      let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
      cells (shellPath C (atCell W (k-1)) (atCell W (j+1))) ⊆ Bᶜ) :
    badVisits B (spliceStep B W) < badVisits B W := by
  have hk := first_bad h
  have hj := last_component_index h
  have hp := (badVisits_eq_zero_iff B _).mpr
    (take_before_first_bad h (Nat.sub_le k 1))
  have hs := (badVisits_eq_zero_iff B _).mpr hgood
  simp only [spliceStep, h]
  rw [badVisits_append, badVisits_append, hp, hs, zero_add, zero_add]
  exact badVisits_drop_strict hk.1 hk.2.1 (by omega)

theorem spliceStep_eq_self_of_good {B : Set Vertex} {W : List Vertex}
    (h : cells W ⊆ Bᶜ) : spliceStep B W = W := by
  simp [spliceStep, (badIndices_nil_iff B W).mpr h]

theorem detour_good_of_invariant (B : Set Vertex) (W : List Vertex)
    (I : List Vertex → Prop) (hI : I W)
    (hstep : ∀ V, I V → I (spliceStep B V))
    (hshell : ∀ V, I V → ∀ k ks, badIndices B V = k :: ks →
      let C := component 1 B (atCell V k)
      let j := ((List.range V.length).filter fun l => atCell V l ∈ C).getLast?.getD k
      cells (shellPath C (atCell V (k-1)) (atCell V (j+1))) ⊆ Bᶜ) :
    I (detour B W) ∧ cells (detour B W) ⊆ Bᶜ := by
  have hi : ∀ t, I ((spliceStep B)^[t] W) := by
    intro t
    induction t with
    | zero => exact hI
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  have hcount : ∀ t, badVisits B ((spliceStep B)^[t] W) ≤ badVisits B W - t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      generalize hV : (spliceStep B)^[t] W = V at *
      cases hbad : badIndices B V with
      | nil =>
        have hgood := (badIndices_nil_iff B V).mp hbad
        rw [spliceStep_eq_self_of_good hgood, (badVisits_eq_zero_iff B V).mpr hgood]
        exact Nat.zero_le _
      | cons k ks =>
        have hlt := spliceStep_badVisits_strict hbad (hshell V (by simpa only [hV] using hi t) k ks hbad)
        omega
  refine ⟨hi _, (badVisits_eq_zero_iff B _).mp ?_⟩
  have hc := hcount W.length
  have hb := badVisits_le B W
  change badVisits B ((spliceStep B)^[W.length] W) = 0
  omega

end SFLean.Full.W.RTW070
