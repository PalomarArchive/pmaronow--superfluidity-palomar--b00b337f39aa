module

public import SFLean.Full.Routes.Core
public import Mathlib.Data.List.MinMax
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes
namespace SFLean.Full.W.RTW080

lemma atCell_eq_getElem {K : ℕ} (P : List (Cell K)) (i : ℕ) (hi : i < P.length) :
    atCell P i = P[i] := by
  simp [atCell, List.getElem?_eq_getElem, hi]

lemma edges_eq_zip_rotate {K : ℕ} (P : List (Cell K)) :
    edges P = P.zip (P.rotate 1) := by
  cases P with
  | nil => rfl
  | cons a P => simp [edges, List.rotate_eq_drop_append_take (show 1 ≤ (a :: P).length by simp)]

lemma length_edges {K : ℕ} (P : List (Cell K)) : (edges P).length = P.length := by
  simp [edges_eq_zip_rotate]

lemma edges_getElem {K : ℕ} (P : List (Cell K)) (i : ℕ) (hi : i < P.length) :
    (edges P)[i]'(by simpa [length_edges] using hi) =
      (atCell P i, atCell P ((i+1) % P.length)) := by
  simp [edges_eq_zip_rotate, List.getElem_rotate, atCell_eq_getElem, hi,
    Nat.mod_lt _ (Nat.zero_lt_of_lt hi)]

lemma closed_iff_edges {K : ℕ} (P : List (Cell K)) :
    closed P ↔ ∀ e ∈ edges P, face e.1 e.2 := by
  constructor
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hi' : i < P.length := by simpa [length_edges] using hi
    simpa [edges_getElem P i hi'] using h i hi'
  · intro h i hi
    simpa [edges_getElem P i hi] using h _ (List.getElem_mem (l := edges P)
      (n := i) (by simpa [length_edges] using hi))

lemma edges_rotate {K : ℕ} (P : List (Cell K)) (n : ℕ) :
    edges (P.rotate n) = (edges P).rotate n := by
  simp only [edges_eq_zip_rotate, List.zip_eq_zipWith]
  rw [List.zipWith_rotate_distrib _ P (P.rotate 1) n (by simp)]
  simp only [List.rotate_rotate]
  rw [Nat.add_comm n 1]

lemma closed_rotate {K : ℕ} (P : List (Cell K)) (hP : closed P) (n : ℕ) :
    closed (P.rotate n) := by
  rw [closed_iff_edges] at hP ⊢
  intro e he
  exact hP e (List.mem_rotate.mp (edges_rotate P n ▸ he))

lemma area_rotate (P : List Vertex) (n : ℕ) : area (P.rotate n) = area P := by
  unfold area
  rw [edges_rotate]
  exact ((List.rotate_perm (edges P) n).map _).sum_eq

lemma area_length_two (P : List Vertex) (hP : closed P) (hlen : P.length = 2) :
    area P = 0 := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
  have hab : face a b := by simpa [closed, atCell] using hP 0 (by simp)
  obtain ⟨i, hi, hrest⟩ := hab
  have hprod : (intCoord b 0 - intCoord a 0) * (intCoord b 1 - intCoord a 1) = 0 := by
    by_cases he : i = 0
    · have h := hrest 1 (by simpa [he])
      have h' : intCoord a 1 = intCoord b 1 := h
      rw [h', sub_self, mul_zero]
    · have h := hrest 0 (Ne.symm he)
      have h' : intCoord a 0 = intCoord b 0 := h
      rw [h', sub_self, zero_mul]
  have hprod' : ((intCoord b 0 : ℝ) - intCoord a 0) *
      ((intCoord b 1 : ℝ) - intCoord a 1) = 0 := by exact_mod_cast hprod
  simp [area, edges]
  nlinarith

lemma cellLT_irrefl {K : ℕ} (x : Cell K) : ¬ cellLT x x := by
  rintro ⟨i, _, hi⟩
  exact (lt_irrefl _ hi)

lemma cellLT_trans {K : ℕ} {x y z : Cell K} (hxy : cellLT x y) (hyz : cellLT y z) :
    cellLT x z := by
  obtain ⟨i, hi, hxi⟩ := hxy
  obtain ⟨j, hj, hyj⟩ := hyz
  rcases lt_trichotomy i j with hij | hij | hij
  · refine ⟨i, fun k hk => (hi k hk).trans (hj k (hk.trans hij)), ?_⟩
    simpa [hj i hij] using hxi
  · subst j
    exact ⟨i, fun k hk => (hi k hk).trans (hj k hk), hxi.trans hyj⟩
  · refine ⟨j, fun k hk => (hi k (hk.trans hij)).trans (hj k hk), ?_⟩
    simpa [hi j hij] using hyj

lemma fold_min_desc {K : ℕ} (P : List (Cell K)) (l : List ℕ) (i : ℕ) :
    let m := l.foldl (fun i j => if cellLT (atCell P j) (atCell P i) then j else i) i
    cellLT (atCell P m) (atCell P i) ∨ atCell P m = atCell P i := by
  induction l generalizing i with
  | nil => exact Or.inr rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    split_ifs with hai
    · rcases ih a with ha | ha
      · exact Or.inl (cellLT_trans ha hai)
      · exact Or.inl (ha ▸ hai)
    · exact ih i

lemma fold_min_index {K : ℕ} (P : List (Cell K)) (l : List ℕ) (i : ℕ)
    (hi : i < P.length) (hl : ∀ j ∈ l, j < P.length) :
    let m := l.foldl (fun i j => if cellLT (atCell P j) (atCell P i) then j else i) i
    m < P.length ∧ ∀ j ∈ i :: l, ¬ cellLT (atCell P j) (atCell P m) := by
  induction l generalizing i with
  | nil => simp [hi, cellLT_irrefl]
  | cons j l ih =>
    have hj := hl j (by simp)
    have ht : ∀ k ∈ l, k < P.length := fun k hk => hl k (by simp [hk])
    simp only [List.foldl_cons]
    split_ifs with hji
    · obtain ⟨hm, hmin⟩ := ih j hj ht
      refine ⟨hm, ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with hki | hk
      · subst k
        intro h
        exact hmin j (by simp) (cellLT_trans hji h)
      · exact hmin k hk
    · obtain ⟨hm, hmin⟩ := ih i hi ht
      refine ⟨hm, ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with hki | hk
      · subst k
        exact hmin i (by simp)
      · rcases List.mem_cons.mp hk with hkj | hk
        · subst k
          intro h
          rcases fold_min_desc P l i with hmi | hmi
          · exact hji (cellLT_trans h hmi)
          · exact hji (hmi ▸ h)
        · exact hmin k (by simp [hk])

lemma fold_zero_of_min {K : ℕ} (P : List (Cell K)) (l : List ℕ)
    (hl : ∀ j ∈ l, ¬ cellLT (atCell P j) (atCell P 0)) :
    l.foldl (fun i j => if cellLT (atCell P j) (atCell P i) then j else i) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldl_cons, if_neg (hl j (by simp))]
    exact ih (fun k hk => hl k (by simp [hk]))

lemma canonical_eq_self_of_min {K : ℕ} (P : List (Cell K))
    (hP : ∀ j < P.length, ¬ cellLT (atCell P j) (atCell P 0)) : canonical P = P := by
  unfold canonical
  rw [fold_zero_of_min P _ (by simpa only [List.mem_range] using hP)]
  simp

lemma atCell_rotate {K : ℕ} (P : List (Cell K)) (n i : ℕ) (hi : i < P.length) :
    atCell (P.rotate n) i = atCell P ((i+n) % P.length) := by
  rw [atCell_eq_getElem _ _ (by simpa using hi), List.getElem_rotate,
    atCell_eq_getElem _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hi))]

lemma canonical_idempotent {K : ℕ} (P : List (Cell K)) : canonical (canonical P) = canonical P := by
  by_cases hP : P = []
  · simp [hP, canonical]
  have hlen : 0 < P.length := List.length_pos_iff.mpr hP
  let m := (List.range P.length).foldl
    (fun i j => if cellLT (atCell P j) (atCell P i) then j else i) 0
  obtain ⟨hm, hmin⟩ := fold_min_index P (List.range P.length) 0 hlen
    (fun j hj => List.mem_range.mp hj)
  change m < P.length at hm
  apply canonical_eq_self_of_min
  intro j hj
  change j < (P.rotate m).length at hj
  have hj' : j < P.length := by simpa using hj
  change ¬ cellLT (atCell (P.rotate m) j) (atCell (P.rotate m) 0)
  rw [atCell_rotate P m j hj', atCell_rotate P m 0 hlen, Nat.zero_add, Nat.mod_eq_of_lt hm]
  exact hmin _ (by simp [Nat.mod_lt _ hlen])

lemma canonical_route {K : ℕ} (P : List (Cell K)) (hP : closed P)
    (hnd : P.Nodup) (hlen : 3 ≤ P.length) :
    isRoute (canonical P) ∧ (canonical P).length = P.length ∧
      cells (canonical P) = cells P := by
  have hl : (canonical P).length = P.length := by simp [canonical]
  refine ⟨⟨closed_rotate P hP _, ?_, by omega, canonical_idempotent P⟩, hl, ?_⟩
  · simpa [canonical] using hnd
  · ext x
    simp [cells, canonical]

lemma area_canonical (P : List Vertex) : area (canonical P) = area P :=
  area_rotate P _

end SFLean.Full.W.RTW080
