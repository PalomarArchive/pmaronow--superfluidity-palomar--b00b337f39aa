module

public import SFLean.W.RTW079.Lattice
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Pairwise

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW079

theorem atCell_eq {W : List Vertex} {i : ℕ} (hi : i < W.length) :
    atCell W i = W[i] := by simp [atCell, hi]

theorem openWalk_iff_chain (W : List Vertex) : openWalk W ↔ W.IsChain face := by
  rw [List.isChain_iff_getElem]
  constructor
  · intro h i hi
    simpa only [atCell_eq (show i < W.length by omega), atCell_eq hi] using h i hi
  · intro h i hi
    simpa only [atCell_eq (show i < W.length by omega), atCell_eq hi] using h i hi

theorem walk_reach (W : List Vertex) (hW : openWalk W) (D : Set Vertex)
    (l r : ℕ) (hlr : l ≤ r) (hr : r < W.length)
    (hD : ∀ i, l ≤ i → i ≤ r → atCell W i ∈ D) :
    nnReach D (atCell W l) (atCell W r) := by
  induction r, hlr using Nat.le_induction with
  | base => exact ⟨hD l le_rfl le_rfl, hD l le_rfl le_rfl, .refl⟩
  | @succ r hlr ih =>
    have ih' := ih (by omega) (fun i hi hir => hD i hi (by omega))
    exact ⟨ih'.1, hD (r+1) (by omega) le_rfl,
      ih'.2.2.tail ⟨ih'.2.1, hD (r+1) (by omega) le_rfl, hW r hr⟩⟩

theorem nnReach_symm {D : Set Vertex} {a b : Vertex} (h : nnReach D a b) :
    nnReach D b a := by
  rcases h with ⟨ha, hb, h⟩
  refine ⟨hb, ha, ?_⟩
  clear ha hb
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl => exact .refl
  | single h => exact .single ⟨h.2.1, h.1, face_symm h.2.2⟩
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

theorem nnReach_trans {D : Set Vertex} {a b c : Vertex}
    (h : nnReach D a b) (g : nnReach D b c) : nnReach D a c :=
  ⟨h.1, g.2.1, h.2.2.trans g.2.2⟩

theorem exterior_of_reach {C : Set Vertex} {a b : Vertex}
    (ha : a ∈ exterior C) (h : nnReach Cᶜ a b) : b ∈ exterior C := by
  refine ⟨h.2.1, ha.2.mono ?_⟩
  intro y hy
  exact nnReach_trans (nnReach_symm h) hy

theorem chain_join {U V : List Vertex} {a : Vertex}
    (hU : U.IsChain face) (hV : V.IsChain face)
    (hu : U.getLast? = some a) (hv : V.head? = some a) :
    (U.dropLast ++ V).IsChain face ∧
      (U.dropLast ++ V).head? = U.head? ∧
      (U.dropLast ++ V).getLast? = V.getLast? := by
  have heU : U = U.dropLast ++ [a] := by
    simpa only [hu, Option.toList_some] using (List.dropLast_append_getLast? (l := U) a (by simpa [hu] : a ∈ U.getLast?)).symm
  obtain ⟨T, rfl⟩ : ∃ T, V = a :: T := by
    cases V with
    | nil => simp at hv
    | cons v T =>
      have hva : v = a := by simpa using hv
      exact ⟨T, by rw [hva]⟩
  refine ⟨?_, ?_, List.getLast?_append_of_ne_nil _ (by simp)⟩
  · have h := (heU ▸ hU).append_overlap (l₃ := _) hV (by simp : [a] ≠ [])
    simpa only [List.append_assoc, List.singleton_append] using h
  · have hh := congrArg List.head? heU
    cases he : U.dropLast with
    | nil => simpa only [he, List.nil_append, List.head?_cons] using hh.symm
    | cons u us =>
      have hh' : U.head? = some u := by simpa only [he, List.cons_append, List.head?_cons] using hh
      simpa only [he, List.cons_append, List.head?_cons] using hh'.symm

def axisAt (x : Vertex) (i : Fin 3) (d : ℤ) (k : ℕ) : Vertex :=
  ofInt fun j => intCoord x j + if j = i then Int.sign d * (k : ℤ) else 0

theorem axisAt_zero (x : Vertex) (i : Fin 3) (d : ℤ) : axisAt x i d 0 = x := by
  apply vertexEquiv.injective
  funext j
  change intCoord (axisAt x i d 0) j = intCoord x j
  simp only [axisAt, ofInt, intCoord, Nat.cast_zero, mul_zero, ite_self]
  change intCoord x j + 0 = intCoord x j
  omega

theorem axisAt_face (x : Vertex) (i : Fin 3) {d : ℤ} (hd : d ≠ 0) (k : ℕ) :
    face (axisAt x i d k) (axisAt x i d (k+1)) := by
  apply (face_dictionary _ _).2
  refine ⟨i, ?_, ?_⟩
  · change |(intCoord x i + if i=i then Int.sign d * (k : ℤ) else 0) -
      (intCoord x i + if i=i then Int.sign d * ((k+1 : ℕ) : ℤ) else 0)| = 1
    simp only [ite_true]
    rcases lt_or_gt_of_ne hd with hd | hd
    · rw [Int.sign_eq_neg_one_of_neg hd]; simp
    · rw [Int.sign_eq_one_of_pos hd]; simp
  · intro j hj
    change intCoord x j + (if j=i then _ else 0) = intCoord x j + (if j=i then _ else 0)
    simp [hj]

theorem axis_list (x : Vertex) (i : Fin 3) (d : ℤ) :
    x :: axisTail x i d = (List.range (d.natAbs+1)).map (axisAt x i d) := by
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, axisAt_zero]
  congr 1
  simp only [axisTail, axisAt, List.bind_eq_flatMap, List.pure_def, List.map_eq_flatMap, List.flatMap_assoc, List.flatMap_singleton]
  simp only [Function.comp_def, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]

theorem axis_path (x : Vertex) (i : Fin 3) (d : ℤ) :
    (x :: axisTail x i d).IsChain face ∧
      (x :: axisTail x i d).getLast? = some (axisAt x i d d.natAbs) := by
  rw [axis_list]
  refine ⟨?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro k hk
    have hd : d ≠ 0 := by intro he; simp [he] at hk
    simpa using axisAt_face x i hd k
  · rw [List.getLast?_eq_getElem?]
    simp

theorem sign_mul_abs (d : ℤ) : Int.sign d * |d| = d := by
  simpa only [Int.natCast_natAbs] using Int.sign_mul_natAbs d

theorem refine_path (a b : Vertex) :
    (refine a b).IsChain face ∧ (refine a b).head? = some a ∧
      (refine a b).getLast? = some b := by
  let c := ofInt ![intCoord b 0, intCoord a 1, intCoord a 2]
  let d := ofInt ![intCoord b 0, intCoord b 1, intCoord a 2]
  have h0 : axisAt a 0 (intCoord b 0-intCoord a 0) (intCoord b 0-intCoord a 0).natAbs = c := by
    apply vertexEquiv.injective
    funext j
    change intCoord (axisAt a 0 _ _) j = intCoord c j
    fin_cases j <;> norm_num [axisAt, intCoord, ofInt, c, Int.sign_mul_natAbs, sign_mul_abs] <;> omega
  have h1 : axisAt c 1 (intCoord b 1-intCoord a 1) (intCoord b 1-intCoord a 1).natAbs = d := by
    apply vertexEquiv.injective
    funext j
    change intCoord (axisAt c 1 _ _) j = intCoord d j
    fin_cases j <;> norm_num [axisAt, intCoord, ofInt, c, d, Int.sign_mul_natAbs, sign_mul_abs] <;> omega
  have h2 : axisAt d 2 (intCoord b 2-intCoord a 2) (intCoord b 2-intCoord a 2).natAbs = b := by
    apply vertexEquiv.injective
    funext j
    change intCoord (axisAt d 2 _ _) j = intCoord b j
    fin_cases j <;> norm_num [axisAt, intCoord, ofInt, d, Int.sign_mul_natAbs, sign_mul_abs] <;> omega
  have p0 := axis_path a 0 (intCoord b 0-intCoord a 0)
  have p1 := axis_path c 1 (intCoord b 1-intCoord a 1)
  have p2 := axis_path d 2 (intCoord b 2-intCoord a 2)
  rw [h0] at p0
  rw [h1] at p1
  rw [h2] at p2
  have append_tail {U V : List Vertex} {v : Vertex} (hU : U.IsChain face)
      (hV : (v :: V).IsChain face) (hu : U.getLast? = some v) :
      (U ++ V).IsChain face ∧ (U ++ V).getLast? = (v :: V).getLast? := by
    have he : U = U.dropLast ++ [v] := by
      simpa [hu] using (List.dropLast_append_getLast? (l := U) v (by simpa [hu] : v ∈ U.getLast?)).symm
    obtain ⟨h, _, hl⟩ := chain_join hU hV hu (by simp)
    have he' : U.dropLast ++ (v :: V) = U ++ V := by
      rw [← List.singleton_append, ← List.append_assoc, ← he]
    exact ⟨he' ▸ h, congrArg List.getLast? he' ▸ hl⟩
  obtain ⟨hc, hlc⟩ := append_tail p0.1 p1.1 p0.2
  have hlc' : ((a :: axisTail a 0 (intCoord b 0-intCoord a 0)) ++
      axisTail c 1 (intCoord b 1-intCoord a 1)).getLast? = some d := hlc.trans p1.2
  obtain ⟨hd, hld⟩ := append_tail hc p2.1 hlc'
  exact ⟨by simpa [refine, c, d, List.append_assoc] using hd,
    by simp [refine], by simpa [refine, c, d, List.append_assoc] using hld.trans p2.2⟩

theorem segment_path (n : ℕ) (f : ℕ → Vertex) :
    (SFLean.Full.Routes.segment n f).IsChain face ∧
    (SFLean.Full.Routes.segment n f).head? = some (f 0) ∧
    (SFLean.Full.Routes.segment n f).getLast? = some (f n) := by
  induction n with
  | zero => simp [SFLean.Full.Routes.segment]
  | succ n ih =>
    obtain ⟨hc, hh, hl⟩ := refine_path (f n) (f (n+1))
    have he : SFLean.Full.Routes.segment (n+1) f =
        (SFLean.Full.Routes.segment n f).dropLast ++ refine (f n) (f (n+1)) := by
      have hp : (refine (f n) (f (n+1))).dropLast ++ [f (n+1)] =
          refine (f n) (f (n+1)) := by
        simpa [hl] using List.dropLast_append_getLast? (l := refine (f n) (f (n+1))) (f (n+1)) (by simpa [hl] : f (n+1) ∈ (refine (f n) (f (n+1))).getLast?)
      simp only [SFLean.Full.Routes.segment, List.range_succ, List.flatMap_append,
        List.flatMap_singleton, List.dropLast_concat, List.append_assoc, hp]
    rw [he]
    obtain ⟨h, hh', hl'⟩ := chain_join ih.1 hc ih.2.2 hh
    exact ⟨h, hh'.trans ih.2.1, hl'.trans hl⟩

end SFLean.Full.W.RTW079
