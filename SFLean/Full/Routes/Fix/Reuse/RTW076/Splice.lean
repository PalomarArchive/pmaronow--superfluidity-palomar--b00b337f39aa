module

-- Reused proof work from RTW076.
public import SFLean.Full.Routes.Fix.Reuse.RTW076.Components

@[expose] public section

noncomputable section

open SFLean.Full.Routes
open scoped Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW076

lemma first_bad {B : Set Vertex} {W : List Vertex} {k : ℕ} {ks : List ℕ}
    (h : badIndices B W = k :: ks) :
    k < W.length ∧ atCell W k ∈ B ∧ ∀ i < k, atCell W i ∉ B := by
  have hk : k ∈ badIndices B W := by rw [h]; simp
  have hk' : k < W.length ∧ atCell W k ∈ B := by
    simpa only [badIndices, List.mem_filter, List.mem_range, decide_eq_true_eq] using hk
  refine ⟨hk'.1, hk'.2, ?_⟩
  intro i hi hib
  have him : i ∈ badIndices B W := by
    simp only [badIndices, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hi.trans hk'.1, hib⟩
  have hsort : (badIndices B W).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  rw [h, List.pairwise_cons] at hsort
  rw [h, List.mem_cons] at him
  rcases him with he | him
  · omega
  · have hh := hsort.1 i him
    omega

lemma last_filtered {p : ℕ → Prop} {n k : ℕ}
    (hk : k ∈ (List.range n).filter fun i => p i) :
    let j := (((List.range n).filter fun i => p i).getLast?).getD k
    j < n ∧ p j ∧ k ≤ j ∧ ∀ i < n, p i → i ≤ j := by
  let L := (List.range n).filter fun i => p i
  have hne : L ≠ [] := List.ne_nil_of_mem hk
  have hget := List.getLast?_eq_some_getLast hne
  dsimp only
  rw [hget]
  simp only [Option.getD_some]
  have hj : L.getLast hne ∈ L := List.getLast_mem hne
  have hj' : L.getLast hne < n ∧ p (L.getLast hne) := by
    simpa only [L, List.mem_filter, List.mem_range, decide_eq_true_eq] using hj
  have hsort : L.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  obtain ⟨P, hP⟩ := List.getLast?_eq_some_iff.mp hget
  have hbound : ∀ i ∈ L, i ≤ L.getLast hne := by
    rw [hP, List.pairwise_append] at hsort
    intro i hi
    rw [hP, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact (hsort.2.2 i hi _ (by simp)).le
    · exact le_rfl
  refine ⟨hj'.1, hj'.2, hbound k hk, ?_⟩
  intro i hi hp
  apply hbound
  simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨hi, hp⟩

lemma take_good {B : Set Vertex} {W : List Vertex} {n : ℕ}
    (hn : n ≤ W.length) (h : ∀ i < n, atCell W i ∉ B) : cells (W.take n) ⊆ Bᶜ := by
  intro z hz
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hz
  have hi' : i < n := by simpa only [List.length_take, Nat.min_eq_left hn] using hi
  have he' : atCell W i = z := by
    rw [atCell_eq_getElem W (by omega)]
    simpa only [List.getElem_take] using he
  exact he' ▸ h i hi'

lemma drop_good {C : Set Vertex} {W : List Vertex} {n : ℕ}
    (h : ∀ i, n ≤ i → i < W.length → atCell W i ∉ C) : cells (W.drop n) ⊆ Cᶜ := by
  intro z hz
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hz
  have hilen : i < W.length - n := by simpa only [List.length_drop] using hi
  have hi' : n + i < W.length := by omega
  have he' : atCell W (n + i) = z := by
    rw [atCell_eq_getElem W hi']
    simpa only [List.getElem_drop] using he
  exact he' ▸ h (n + i) (by omega) hi'

lemma atCell_head {W : List Vertex} {a : Vertex} (h : W.head? = some a) :
    atCell W 0 = a := by
  simp only [atCell, ← List.head?_eq_getElem?, h, Option.getD_some]

lemma atCell_last {W : List Vertex} {a : Vertex} (h : W.getLast? = some a) :
    atCell W (W.length - 1) = a := by
  simp only [atCell, ← List.getLast?_eq_getElem?, h, Option.getD_some]

lemma splice_path {B : Set Vertex} {W : List Vertex} {a b : Vertex}
    (hW : openWalk W) (hh : W.head? = some a) (hl : W.getLast? = some b)
    {k : ℕ} {ks : List ℕ} (hbad : badIndices B W = k :: ks)
    (hf : (component 1 B (atCell W k)).Finite)
    (ha : a ∈ exterior (component 1 B (atCell W k)))
    (hb : b ∈ exterior (component 1 B (atCell W k))) :
    openWalk (spliceStep B W) ∧ (spliceStep B W).head? = some a ∧
      (spliceStep B W).getLast? = some b ∧
      cells (W.take (k - 1) ++ shellPath (component 1 B (atCell W k))
        (atCell W (k - 1))
        (atCell W ((((List.range W.length).filter fun i =>
          atCell W i ∈ component 1 B (atCell W k)).getLast?).getD k + 1))) ⊆ Bᶜ := by
  let C := component 1 B (atCell W k)
  let j := (((List.range W.length).filter fun i => atCell W i ∈ C).getLast?).getD k
  obtain ⟨hk, hkb, hbefore⟩ := first_bad hbad
  have hkC : atCell W k ∈ C := ⟨hkb, hkb, .refl⟩
  have hkL : k ∈ (List.range W.length).filter fun i => atCell W i ∈ C := by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hk, hkC⟩
  obtain ⟨hj, hjC, hkj, hafter⟩ := last_filtered hkL
  change j < W.length at hj
  change atCell W j ∈ C at hjC
  change k ≤ j at hkj
  change ∀ i < W.length, atCell W i ∈ C → i ≤ j at hafter
  have hkpos : 0 < k := by
    by_contra h
    have he : k = 0 := by omega
    have : atCell W k = a := he ▸ atCell_head hh
    exact ha.1 (this ▸ hkC)
  have hjend : j + 1 < W.length := by
    by_contra h
    have he : j = W.length - 1 := by omega
    have : atCell W j = b := he ▸ atCell_last hl
    exact hb.1 (this ▸ hjC)
  have hpre : cells (W.take k) ⊆ Cᶜ := by
    intro z hz hzC
    exact take_good hk.le hbefore hz hzC.2.1
  have hpost : cells (W.drop (j + 1)) ⊆ Cᶜ := drop_good (by
    intro i hi hiW hiC
    have := hafter i hiW hiC
    omega)
  have hpend : (W.take k).getLast? = some (atCell W (k - 1)) := by
    have he := (middle_endpoints W (m := 0) (n := k - 1) (by omega) (by omega)).2
    simpa only [List.drop_zero, show k - 1 + 1 - 0 = k by omega] using he
  have hpreach : nnReach Cᶜ a (atCell W (k - 1)) := reach_of_path
    ⟨(openWalk_iff_chain _).mpr (((openWalk_iff_chain W).mp hW).take k),
      by simpa [List.head?_take, hkpos.ne'] using hh, hpend, hpre⟩
  have hposthead : (W.drop (j + 1)).head? = some (atCell W (j + 1)) := by
    simp [List.head?_eq_getElem?, List.getElem?_drop, atCell, hjend]
  have hpostlast : (W.drop (j + 1)).getLast? = some b := by
    simpa [List.getLast?_drop, Nat.not_le.mpr hjend] using hl
  have hpostreach : nnReach Cᶜ (atCell W (j + 1)) b := reach_of_path
    ⟨(openWalk_iff_chain _).mpr (((openWalk_iff_chain W).mp hW).drop (j + 1)),
      hposthead, hpostlast, hpost⟩
  have hashell : atCell W (k - 1) ∈ shell C :=
    ⟨exterior_of_reach ha hpreach, atCell W k, hkC,
      by
        have hface := hW (k - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hface
        exact face_dist hface⟩
  have hbshell : atCell W (j + 1) ∈ shell C :=
    ⟨exterior_of_reach hb (nnReach_symm hpostreach), atCell W j, hjC,
      face_dist (face_symm (hW j (by omega)))⟩
  have hpath := shellPath_spec hf (component_connected hkb) hashell hbshell
  have hr := replace_arc hW (m := k - 1) (n := j + 1) (by omega) hjend
    hpath.1 hpath.2.1 hpath.2.2.1
  have hstep : spliceStep B W = W.take (k - 1) ++
      shellPath C (atCell W (k - 1)) (atCell W (j + 1)) ++ W.drop (j + 2) := by
    simp only [spliceStep, hbad]
    rfl
  rw [hstep]
  refine ⟨hr.1, hr.2.1.trans hh, hr.2.2.trans hl, ?_⟩
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact take_good (by omega) (fun i hi => hbefore i (by omega)) hz
  · exact shell_good hkb (hpath.2.2.2 hz)

lemma drop_min_length (W : List Vertex) (n : ℕ) :
    W.drop (min n W.length) = W.drop n := by
  by_cases hn : n ≤ W.length
  · rw [Nat.min_eq_left hn]
  · rw [Nat.min_eq_right (by omega), List.drop_length,
      List.drop_eq_nil_of_le (by omega)]

theorem iterated_suffix {B : Set Vertex} {W : List Vertex} {a b : Vertex}
    (hW : openWalk W) (hh : W.head? = some a) (hl : W.getLast? = some b)
    (hcomp : ∀ z ∈ W, z ∈ B → (component 1 B z).Finite ∧
      a ∈ exterior (component 1 B z) ∧ b ∈ exterior (component 1 B z)) :
    ∀ t : ℕ, openWalk ((spliceStep B)^[t] W) ∧
      ((spliceStep B)^[t] W).head? = some a ∧
      ((spliceStep B)^[t] W).getLast? = some b ∧
      ∃ i ≤ W.length, ∃ G : List Vertex, cells G ⊆ Bᶜ ∧
        (spliceStep B)^[t] W = G ++ W.drop i := by
  intro t
  induction t with
  | zero =>
    refine ⟨hW, hh, hl, 0, Nat.zero_le _, [], ?_, ?_⟩
    · simp [cells]
    · simp
  | succ t ih =>
    let V := (spliceStep B)^[t] W
    obtain ⟨hV, hhV, hlV, i, hi, G, hG, hVG⟩ := ih
    simp only [Function.iterate_succ_apply']
    change openWalk (spliceStep B V) ∧ (spliceStep B V).head? = some a ∧
      (spliceStep B V).getLast? = some b ∧
      ∃ i ≤ W.length, ∃ G : List Vertex, cells G ⊆ Bᶜ ∧
        spliceStep B V = G ++ W.drop i
    change V = G ++ W.drop i at hVG
    cases hbad : badIndices B V with
    | nil =>
      have he : spliceStep B V = V := by simp only [spliceStep, hbad]
      rw [he]
      exact ⟨hV, hhV, hlV, i, hi, G, hG, hVG⟩
    | cons k ks =>
      obtain ⟨hk, hkb, _⟩ := first_bad hbad
      have hzk : atCell V k ∈ V := by
        rw [atCell_eq_getElem V hk]
        exact List.getElem_mem hk
      have hzW : atCell V k ∈ W := by
        have hzk' : atCell V k ∈ G ++ W.drop i := by simpa only [← hVG] using hzk
        rcases List.mem_append.mp hzk' with hzk | hzk
        · exact False.elim (hG hzk hkb)
        · exact List.mem_of_mem_drop hzk
      obtain ⟨hf, ha, hb⟩ := hcomp (atCell V k) hzW hkb
      have hs := splice_path hV hhV hlV hbad hf ha hb
      let C := component 1 B (atCell V k)
      let j := (((List.range V.length).filter fun l => atCell V l ∈ C).getLast?).getD k
      let P := V.take (k - 1) ++ shellPath C (atCell V (k - 1)) (atCell V (j + 1))
      have hP : cells P ⊆ Bᶜ := hs.2.2.2
      have hGl : G.length ≤ k := by
        by_contra hn
        have hkG : k < G.length := by omega
        have he : atCell V k = G[k] := by
          rw [hVG, atCell_eq_getElem _ (by simp only [List.length_append]; omega)]
          exact List.getElem_append_left hkG
        exact hG (he ▸ List.getElem_mem hkG) hkb
      have hkC : k ∈ (List.range V.length).filter fun l => atCell V l ∈ C := by
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hk, hkb, hkb, .refl⟩
      have hkj : k ≤ j := (last_filtered hkC).2.2.1
      let q := i + (j + 2 - G.length)
      have hdrop : V.drop (j + 2) = W.drop q := by
        rw [hVG, List.drop_append, List.drop_eq_nil_of_le (by omega),
          List.nil_append, List.drop_drop]
      have hstep : spliceStep B V = P ++ V.drop (j + 2) := by
        simp only [spliceStep, hbad]
        rfl
      refine ⟨hs.1, hs.2.1, hs.2.2.1, min q W.length, Nat.min_le_right _ _, P, hP, ?_⟩
      rw [hstep, hdrop, drop_min_length]

end SFLean.Full.Routes.Fix.Reuse.RTW076
