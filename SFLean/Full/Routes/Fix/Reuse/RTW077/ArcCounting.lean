module

-- Reused proof work from RTW077.
public import SFLean.Full.Routes.RouterNodes
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Int.Interval

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW077

open SFLean.Full.Routes

theorem atCell_eq_getElem (P : List Vertex) (k : ℕ) (hk : k < P.length) :
    atCell P k = P[k] := by
  simp [atCell, List.getElem?_eq_getElem hk]

theorem map_range_atCell (P : List Vertex) :
    (List.range P.length).map (atCell P) = P := by
  apply List.ext_getElem
  · simp
  · intro n hn hn'
    simp [List.getElem_map, atCell_eq_getElem P n hn']

theorem index_level_count (P : List Vertex) (level : Vertex → ℤ) (t : ℤ) :
    ((Finset.range P.length).filter fun a => level (atCell P a) = t).card =
      (P.filter fun z => level z = t).length := by
  have hcard := (show (List.range P.length).Nodup from List.nodup_range).card_eq_countP
    (P := fun a => level (atCell P a) = t)
  rw [List.toFinset_range, List.countP_eq_length_filter] at hcard
  rw [hcard]
  have h := congrArg (fun Q : List Vertex =>
    (Q.filter fun z => level z = t).length) (map_range_atCell P)
  simpa only [List.filter_map, List.length_map, Function.comp_def] using h

theorem atCell_append_drop (G P : List Vertex) (i k : ℕ)
    (hk : G.length ≤ k) :
    atCell (G ++ P.drop i) k = atCell P (i + (k - G.length)) := by
  simp only [atCell, List.getElem?_append_right hk, List.getElem?_drop]

theorem badIndex_in_suffix (B : Set Vertex) (G P : List Vertex) (i k : ℕ)
    (hgood : cells G ⊆ Bᶜ) (hbad : atCell (G ++ P.drop i) k ∈ B) :
    G.length ≤ k := by
  by_contra h
  have hkG : k < G.length := by omega
  have he : atCell (G ++ P.drop i) k = G[k] := by
    simp [atCell, List.getElem?_append_left hkG, List.getElem?_eq_getElem hkG]
  exact (hgood (List.getElem_mem hkG)) (he ▸ hbad)

theorem last_component_visit (B : Set Vertex) (W : List Vertex) (k : ℕ) (ks : List ℕ)
    (hbad : badIndices B W = k :: ks) :
    let C := component 1 B (atCell W k)
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    k < W.length ∧ atCell W k ∈ C ∧ j < W.length ∧ atCell W j ∈ C := by
  have hk : k ∈ badIndices B W := by rw [hbad]; simp
  have hk' : k < W.length ∧ atCell W k ∈ B := by
    simpa only [badIndices, List.mem_filter, List.mem_range, decide_eq_true_eq] using hk
  let C := component 1 B (atCell W k)
  have hkC : atCell W k ∈ C := ⟨hk'.2, hk'.2, .refl⟩
  let L := (List.range W.length).filter fun l => atCell W l ∈ C
  have hkL : k ∈ L := by simp [L, hk'.1, hkC]
  have hne : L ≠ [] := List.ne_nil_of_mem hkL
  have hjL : L.getLast?.getD k ∈ L := by
    rw [List.getLast?_eq_some_getLast hne]
    exact List.getLast_mem hne
  have hj : L.getLast?.getD k < W.length ∧ atCell W (L.getLast?.getD k) ∈ C := by
    simpa only [L, List.mem_filter, List.mem_range, decide_eq_true_eq] using hjL
  exact ⟨hk'.1, hkC, hj⟩

/-- Count an interval of occurrences by its integer levels. -/
theorem index_span_bound (P : List Vertex) (f : ℕ → ℤ)
    (q m k j : ℕ) (hk : k ≤ j) (hj : j < P.length)
    (hcap : ∀ t : ℤ,
      ((Finset.range P.length).filter fun a => f a = t).card ≤ q)
    (hbetween : ∀ a, k ≤ a → a ≤ j →
      min (f k) (f j) ≤ f a ∧ f a ≤ max (f k) (f j))
    (hspan : (f j - f k).natAbs < m) :
    j + 2 - k ≤ q * m + 1 := by
  let s := Finset.Icc k j
  let u := Finset.uIcc (f k) (f j)
  have hs : s.card = j + 1 - k := Nat.card_Icc k j
  have hu : u.card ≤ m := by
    simp only [u, Int.card_uIcc]
    omega
  have hmap : Set.MapsTo f s u := by
    intro a ha
    exact Finset.mem_uIcc.mpr (hbetween a (Finset.mem_Icc.mp ha).1
      (Finset.mem_Icc.mp ha).2)
  have hcount : s.card ≤ u.card * q := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    calc
      _ ≤ ∑ t ∈ u, q := by
        apply Finset.sum_le_sum
        intro t _
        apply le_trans (Finset.card_le_card ?_) (hcap t)
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_Icc, s] at ha
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, ha.2⟩
      _ = u.card * q := by simp
  have hcount' : j + 1 - k ≤ q * m := by
    calc
      _ ≤ u.card * q := by rwa [hs] at hcount
      _ = q * u.card := Nat.mul_comm _ _
      _ ≤ q * m := Nat.mul_le_mul_left q hu
  omega

/-- Transfer the level count to a walk with a good prefix and an original suffix. -/
theorem removed_arc_of_good_prefix (B : Set Vertex) (G P : List Vertex) (i k : ℕ)
    (ks : List ℕ) (level : Vertex → ℤ)
    (hgood : cells G ⊆ Bᶜ)
    (hcap : ∀ t : ℤ, (P.filter fun z => level z = t).length ≤ 5)
    (hbetween : ∀ a c, a ≤ c → c < P.length → ∀ r, a ≤ r → r ≤ c →
      min (level (atCell P a)) (level (atCell P c)) ≤ level (atCell P r) ∧
      level (atCell P r) ≤ max (level (atCell P a)) (level (atCell P c)))
    (hbad : badIndices B (G ++ P.drop i) = k :: ks)
    (hdiam : ∀ y ∈ component 1 B (atCell (G ++ P.drop i) k),
      ∀ z ∈ component 1 B (atCell (G ++ P.drop i) k),
      (level z - level y).natAbs < (component 1 B (atCell (G ++ P.drop i) k)).ncard) :
    let W := G ++ P.drop i
    let C := component 1 B (atCell W k)
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    j + 2 - k ≤ 6 * C.ncard := by
  let W := G ++ P.drop i
  let C := component 1 B (atCell W k)
  let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
  change j + 2 - k ≤ 6 * C.ncard
  have hvisit := last_component_visit B W k ks hbad
  change k < W.length ∧ atCell W k ∈ C ∧ j < W.length ∧ atCell W j ∈ C at hvisit
  obtain ⟨hklen, hkC, hjlen, hjC⟩ := hvisit
  have hm : 0 < C.ncard := by
    have hd := hdiam _ hkC _ hkC
    simpa using hd
  have hkG : G.length ≤ k := badIndex_in_suffix B G P i k hgood hkC.1
  have hjG : G.length ≤ j := badIndex_in_suffix B G P i j hgood hjC.2.1
  by_cases hkj : k ≤ j
  · let a := i + (k - G.length)
    let c := i + (j - G.length)
    have ha : a ≤ c := by dsimp [a, c]; omega
    have hWlen : W.length = G.length + (P.length - i) := by simp [W]
    have hjlen' : j < G.length + (P.length - i) := by rwa [← hWlen]
    have hc : c < P.length := by dsimp [c]; omega
    have heka : atCell W k = atCell P a := atCell_append_drop G P i k hkG
    have hejc : atCell W j = atCell P c := atCell_append_drop G P i j hjG
    have hcount := index_span_bound P (fun r => level (atCell P r)) 5 C.ncard a c ha hc
      (fun t => by rw [index_level_count]; exact hcap t)
      (hbetween a c ha hc)
      (by rw [← heka, ← hejc]; exact hdiam _ hkC _ hjC)
    dsimp [a, c] at hcount
    omega
  · omega

end SFLean.Full.Routes.Fix.Reuse.RTW077
