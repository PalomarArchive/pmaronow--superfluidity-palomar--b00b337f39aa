module

-- Reused proof work from RTW105.
public import SFLean.Full.Routes.Fix.Reuse.RTW105.ArcArea
public import SFLean.Full.Routes.Fix.Reuse.RTW105.Segments
public import Mathlib.Data.List.Pairwise

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.Routes.Fix.Reuse.RTW105

theorem bad_first {B : Set Vertex} {W : List Vertex} {k : ℕ} {ks : List ℕ}
    (hk : badIndices B W = k :: ks) :
    k < W.length ∧ atCell W k ∈ B ∧ ∀ i < k, atCell W i ∉ B := by
  have hmem : k ∈ badIndices B W := by rw [hk]; simp
  have hk' : k < W.length ∧ atCell W k ∈ B := by simpa [badIndices] using hmem
  refine ⟨hk'.1, hk'.2, ?_⟩
  intro i hi hiB
  have himem : i ∈ badIndices B W := by simp [badIndices, hiB, show i < W.length by omega]
  have hs : (k :: ks).Pairwise (· ≤ ·) := by
    rw [← hk]
    exact List.pairwise_le_range.filter _
  have hki : k ≤ i := by simpa [hk] using hs.rel_head (hk ▸ himem)
  omega

theorem last_visit {C : Set Vertex} {W : List Vertex} {k : ℕ}
    (hk : k < W.length) (hkC : atCell W k ∈ C) :
    let J := (List.range W.length).filter fun l => atCell W l ∈ C
    let j := J.getLast?.getD k
    j < W.length ∧ atCell W j ∈ C ∧ k ≤ j ∧
      ∀ i, j < i → i < W.length → atCell W i ∉ C := by
  dsimp only
  let J := (List.range W.length).filter fun l => atCell W l ∈ C
  have hmem : ∀ i, i ∈ J ↔ i < W.length ∧ atCell W i ∈ C := by intro i; simp [J]
  have hkJ : k ∈ J := (hmem k).mpr ⟨hk, hkC⟩
  have hne := List.ne_nil_of_mem hkJ
  have he : J.getLast? = some (J.getLast hne) := List.getLast?_eq_some_getLast hne
  change (J.getLast?.getD k) < _ ∧ _
  rw [he, Option.getD_some]
  have hjJ := List.getLast_mem hne
  have hj := (hmem _).mp hjJ
  have hs : J.Pairwise (· ≤ ·) := List.pairwise_le_range.filter _
  refine ⟨hj.1, hj.2, hs.rel_getLast hkJ, ?_⟩
  intro i hji hi hiC
  have hij := hs.rel_getLast ((hmem i).mpr ⟨hi, hiC⟩)
  omega

theorem walk_reach {W : List Vertex} {S : Set Vertex} (hw : openWalk W)
    (l r : ℕ) (hlr : l ≤ r) (hr : r < W.length)
    (hs : ∀ i, l ≤ i → i ≤ r → atCell W i ∈ S) :
    nnReach S (atCell W l) (atCell W r) := by
  induction r with
  | zero =>
    have hl : l = 0 := by omega
    subst l
    exact ⟨hs 0 (by omega) (by omega), hs 0 (by omega) (by omega), .refl⟩
  | succ r ih =>
    by_cases hl : l = r+1
    · subst l
      exact ⟨hs _ (by omega) (by omega), hs _ (by omega) (by omega), .refl⟩
    · have hprev := ih (by omega) (by omega) (fun i hi hir => hs i hi (by omega))
      exact ⟨hprev.1, hs _ hlr le_rfl,
        hprev.2.2.tail ⟨hprev.2.1, hs _ hlr le_rfl, hw r hr⟩⟩

theorem getElem?_atCell (W : List Vertex) (i : ℕ) (hi : i < W.length) :
    W[i]? = some (atCell W i) := by
  simp only [atCell_getElem hi, List.getElem?_eq_getElem hi]

theorem atCell_head {W : List Vertex} {a : Vertex} (ha : W.head? = some a) :
    atCell W 0 = a := by
  cases W with
  | nil => simp at ha
  | cons x xs => simpa [atCell] using ha

theorem atCell_last {W : List Vertex} {a : Vertex} (ha : W.getLast? = some a) :
    atCell W (W.length-1) = a := by
  simpa only [atCell, List.getLast?_eq_getElem?, Option.getD_some]
    using congrArg (fun o => o.getD default) ha

theorem slice_spec (W : List Vertex) (l u : ℕ) (hlu : l < u) (hu : u ≤ W.length) :
    let A := (W.drop l).take (u-l)
    W = W.take l ++ A ++ W.drop u ∧ A.length = u-l ∧
      A.head? = some (atCell W l) ∧ A.getLast? = some (atCell W (u-1)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd : (W.drop l).drop (u-l) = W.drop u := by
      rw [List.drop_drop]
      congr 1
      omega
    calc
      W = W.take l ++ W.drop l := (List.take_append_drop l W).symm
      _ = W.take l ++ ((W.drop l).take (u-l) ++ (W.drop l).drop (u-l)) := by
        congr 1
        exact (List.take_append_drop (u-l) (W.drop l)).symm
      _ = _ := by rw [hd, List.append_assoc]
  · simp only [List.length_take, List.length_drop]
    omega
  · simp only [List.head?_take, List.head?_drop,
      if_neg (by omega : ¬u-l = 0), getElem?_atCell W l (by omega)]
  · rw [List.getLast?_take, if_neg (by omega : ¬u-l = 0), List.getElem?_drop]
    have hi : l+(u-l-1) = u-1 := by omega
    rw [hi, getElem?_atCell W (u-1) (by omega)]
    rfl

theorem replace_walk {L A Q R : List Vertex} {a b : Vertex}
    (hw : (L ++ A ++ R).IsChain face) (hQ : Q.IsChain face)
    (ha : A.head? = some a) (hb : A.getLast? = some b)
    (hqa : Q.head? = some a) (hqb : Q.getLast? = some b) :
    (L ++ Q ++ R).IsChain face ∧
      (L ++ Q ++ R).head? = (L ++ A ++ R).head? ∧
      (L ++ Q ++ R).getLast? = (L ++ A ++ R).getLast? := by
  obtain ⟨hLA, hR, hAR⟩ := List.isChain_append.mp hw
  obtain ⟨hL, _, hLA⟩ := List.isChain_append.mp hLA
  have hLQ : (L ++ Q).IsChain face := hL.append hQ (by simpa only [ha, hqa] using hLA)
  refine ⟨hLQ.append hR ?_, ?_, ?_⟩
  · simpa only [List.getLast?_append, hb, hqb, Option.or_some] using hAR
  · simp only [List.head?_append, ha, hqa]
  · simp only [List.getLast?_append, hb, hqb]

theorem splice_shell_endpoints {B : Set Vertex} {W : List Vertex} {a b : Vertex}
    {k : ℕ} {ks : List ℕ} (hw : openWalk W)
    (ha : W.head? = some a) (hb : W.getLast? = some b)
    (hk : badIndices B W = k :: ks)
    (haext : a ∈ exterior (component 1 B (atCell W k)))
    (hbext : b ∈ exterior (component 1 B (atCell W k))) :
    let C := component 1 B (atCell W k)
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    1 ≤ k ∧ k ≤ j ∧ j+1 < W.length ∧
      atCell W (k-1) ∈ shell C ∧ atCell W (j+1) ∈ shell C := by
  let C := component 1 B (atCell W k)
  let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
  have hf := bad_first hk
  have hlast := last_visit hf.1 (component_self hf.2.1)
  change j < W.length ∧ atCell W j ∈ C ∧ k ≤ j ∧
    (∀ i, j < i → i < W.length → atCell W i ∉ C) at hlast
  have hkpos : 1 ≤ k := by
    by_contra hh
    have hk0 : k = 0 := by omega
    have hx := component_self hf.2.1
    apply haext.1
    have hka : atCell W k = a := by rw [hk0, atCell_head ha]
    rw [← hka]
    exact hx
  have hjlt : j+1 < W.length := by
    by_contra hh
    have hj : j = W.length-1 := by omega
    have hx := hlast.2.1
    rw [hj, atCell_last hb] at hx
    exact hbext.1 hx
  have hpre : nnReach Cᶜ (atCell W 0) (atCell W (k-1)) :=
    walk_reach hw 0 (k-1) (by omega) (by omega) (by
      intro i _ hi hiC
      exact hf.2.2 i (by omega) (component_subset B _ hiC))
  have hsuf : nnReach Cᶜ (atCell W (j+1)) (atCell W (W.length-1)) :=
    walk_reach hw (j+1) (W.length-1) (by omega) (by omega) (by
      intro i hi hilast
      exact hlast.2.2.2 i (by omega) (by omega))
  rw [atCell_head ha] at hpre
  rw [atCell_last hb] at hsuf
  refine ⟨hkpos, hlast.2.2.1, hjlt, ?_, ?_⟩
  · refine ⟨exterior_of_nnReach haext hpre, atCell W k, component_self hf.2.1, ?_⟩
    have h := hw (k-1) (by omega)
    have he : k-1+1 = k := by omega
    rw [he] at h
    exact face_dist h
  · refine ⟨exterior_of_nnReach hbext (nnReach_symm hsuf), atCell W j, hlast.2.1, ?_⟩
    exact face_dist (face_symm (hw j hjlt))

end SFLean.Full.Routes.Fix.Reuse.RTW105
