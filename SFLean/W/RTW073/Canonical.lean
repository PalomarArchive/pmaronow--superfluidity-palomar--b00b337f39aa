module

public import SFLean.Full.Routes.GeometryNodes
public import Mathlib.Order.PiLex

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RTW073

open SFLean.Full.Routes
open scoped Classical

theorem cellLT_iff {K : ℕ} (x y : Cell K) :
    cellLT x y ↔ toLex (representative x) < toLex (representative y) := Iff.rfl

theorem fold_min (key : ℕ → Lex (Fin 3 → ℤ)) (l : List ℕ) (i : ℕ) :
    key (l.foldl (fun i j => if key j < key i then j else i) i) ≤ key i ∧
    ∀ j ∈ l, key (l.foldl (fun i j => if key j < key i then j else i) i) ≤ key j := by
  induction l generalizing i with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldl_cons]
    split_ifs with h
    · refine ⟨(ih j).1.trans h.le, ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with hkj | hk
      · subst k
        exact (ih j).1
      · exact (ih j).2 k hk
    · refine ⟨(ih i).1, ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact (ih i).1.trans (le_of_not_gt h)
      · exact (ih i).2 k hk

theorem fold_index_lt {K : ℕ} (P : List (Cell K)) (l : List ℕ) (i : ℕ)
    (hi : i < P.length) (hl : ∀ j ∈ l, j < P.length) :
    l.foldl (fun i j => if cellLT (atCell P j) (atCell P i) then j else i) i < P.length := by
  induction l generalizing i with
  | nil => exact hi
  | cons j l ih =>
    simp only [List.foldl_cons]
    apply ih
    · split_ifs
      · exact hl j (by simp)
      · exact hi
    · exact fun k hk => hl k (by simp [hk])

theorem fold_stable {K : ℕ} (P : List (Cell K)) (l : List ℕ) (i : ℕ)
    (h : ∀ j ∈ l, ¬ cellLT (atCell P j) (atCell P i)) :
    l.foldl (fun i j => if cellLT (atCell P j) (atCell P i) then j else i) i = i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldl_cons, ite_eq_right (h j (by simp))]
    exact ih (fun k hk => h k (by simp [hk]))

theorem canonical_length {K : ℕ} (P : List (Cell K)) :
    (canonical P).length = P.length := by
  exact List.length_rotate _ _

theorem canonical_cells {K : ℕ} (P : List (Cell K)) :
    cells (canonical P) = cells P := by
  ext x
  exact List.mem_rotate

theorem canonical_head_min {K : ℕ} (P : List (Cell K)) (hP : 0 < P.length) :
    ∀ x ∈ canonical P, ¬ cellLT x (atCell (canonical P) 0) := by
  let k := (List.range P.length).foldl
    (fun i j => if cellLT (atCell P j) (atCell P i) then j else i) 0
  have hk : k < P.length := fold_index_lt P _ 0 hP (by simp)
  have hhead : atCell (canonical P) 0 = atCell P k := by
    change atCell (P.rotate k) 0 = atCell P k
    simp only [atCell, List.getElem?_rotate hP, Nat.zero_add,
      Nat.mod_eq_of_lt hk]
  intro x hx
  rw [hhead, cellLT_iff]
  have hxP : x ∈ P := List.mem_rotate.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxP
  have hm := (fold_min (fun j => toLex (representative (atCell P j)))
    (List.range P.length) 0).2 j (List.mem_range.mpr hj)
  have hat : atCell P j = P[j] := by simp [atCell, hj]
  change ¬ toLex (representative P[j]) < toLex (representative (atCell P k))
  apply not_lt_of_ge
  simpa only [← cellLT_iff, hat] using hm

theorem canonical_idempotent {K : ℕ} (P : List (Cell K)) :
    canonical (canonical P) = canonical P := by
  by_cases hP : P.length = 0
  · simp_all [canonical, List.length_eq_zero_iff]
  · have hpos : 0 < P.length := Nat.pos_of_ne_zero hP
    have hf : (List.range (canonical P).length).foldl
        (fun i j => if cellLT (atCell (canonical P) j) (atCell (canonical P) i)
          then j else i) 0 = 0 := by
      apply fold_stable
      intro j hj
      apply canonical_head_min P hpos
      have hj' : j < (canonical P).length := List.mem_range.mp hj
      simp [atCell, hj']
    change (canonical P).rotate _ = canonical P
    rw [hf, List.rotate_zero]

theorem edges_eq_zip_rotate {K : ℕ} (P : List (Cell K)) :
    edges P = P.zip (P.rotate 1) := by
  cases P <;> simp [edges]

theorem edges_rotate {K : ℕ} (P : List (Cell K)) (n : ℕ) :
    edges (P.rotate n) = (edges P).rotate n := by
  simp only [edges_eq_zip_rotate, List.zip_eq_zipWith]
  rw [List.zipWith_rotate_distrib _ _ _ _ (by simp)]
  simp only [List.rotate_rotate, Nat.add_comm]

theorem homology_rotate {K : ℕ} (P : List (Cell K)) (n : ℕ) (i : Fin 3) :
    homology (P.rotate n) i = homology P i := by
  unfold homology
  rw [edges_rotate]
  have h := ((edges P).rotate_perm n).map (fun e => intCoord (stepDelta e.1 e.2) i)
  rw [h.sum_eq]

theorem edges_length {K : ℕ} (P : List (Cell K)) : (edges P).length = P.length := by
  simp [edges_eq_zip_rotate]

theorem edges_getElem {K : ℕ} (P : List (Cell K)) (j : ℕ) (hj : j < P.length) :
    (edges P)[j]'(by simpa [edges_length] using hj) =
      (atCell P j, atCell P ((j + 1) % P.length)) := by
  simp [edges_eq_zip_rotate, atCell, hj, Nat.mod_lt _ (Nat.zero_le j |>.trans_lt hj)]

theorem closed_iff_edges {K : ℕ} (P : List (Cell K)) :
    closed P ↔ ∀ e ∈ edges P, face e.1 e.2 := by
  constructor
  · intro h e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hj' : j < P.length := by simpa [edges_length] using hj
    simpa [edges_getElem P j hj'] using h j hj'
  · intro h j hj
    have he := List.getElem_mem (l := edges P) (by simpa [edges_length] using hj)
    simpa [edges_getElem P j hj] using h _ he

theorem closed_rotate {K : ℕ} (P : List (Cell K)) (n : ℕ) (h : closed P) :
    closed (P.rotate n) := by
  rw [closed_iff_edges, edges_rotate]
  intro e he
  exact (closed_iff_edges P).mp h e (List.mem_rotate.mp he)

theorem CanonicalRotationStatement_holds : CanonicalRotationStatement := by
  intro K P _ hc hn hl
  exact ⟨⟨closed_rotate P _ hc, List.nodup_rotate.mpr hn,
    (canonical_length P).symm ▸ hl, canonical_idempotent P⟩,
    canonical_length P, canonical_cells P, fun i => homology_rotate P _ i⟩

end SFLean.Full.W.RTW073
