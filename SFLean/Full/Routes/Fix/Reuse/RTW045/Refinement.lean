module

-- Reused proof work from RTW045.
public import SFLean.Full.Routes.Skeletons
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Range
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace SFLean.Full.Routes.Fix.Reuse.RTW045

open SFLean.Full.Routes

theorem vertex_ext {x y : Vertex} (h : ∀ i, intCoord x i = intCoord y i) : x = y := by
  cases x
  cases y
  congr
  funext i
  exact h i

theorem face_translate (r : Vertex) {x y : Vertex} (h : face x y) :
    face (translate r x) (translate r y) := by
  obtain ⟨i, hi, hj⟩ := h
  change (intCoord x i - intCoord y i).natAbs = 1 at hi
  refine ⟨i, ?_, ?_⟩
  · change (intCoord r i + intCoord x i - (intCoord r i + intCoord y i)).natAbs = 1
    simpa only [add_sub_add_left_eq_sub] using hi
  · intro j hji
    change intCoord r j + intCoord x j = intCoord r j + intCoord y j
    exact congrArg (fun z : ℤ => intCoord r j + z) (hj j hji)

theorem glue_chain {α : Type*} {R : α → α → Prop} {P Q : List α} {a : α}
    (hP : P.IsChain R) (hQ : Q.IsChain R)
    (he : P.getLast? = some a) (hs : Q.head? = some a) :
    (P.dropLast ++ Q).IsChain R := by
  have hp : P.dropLast ++ [a] = P := List.dropLast_append_getLast? _ (by simp [he])
  obtain ⟨q, rfl⟩ : ∃ q, Q = a :: q := by
    cases Q with
    | nil => simp at hs
    | cons b q => simp only [List.head?_cons, Option.some.injEq] at hs; subst b; exact ⟨q, rfl⟩
  have hc := (hp ▸ hP).append_overlap (l₃ := q) hQ (by simp)
  rw [List.append_assoc, List.singleton_append] at hc
  exact hc

theorem axis_arc (x : Vertex) (i : Fin 3) (d : ℤ) :
    ([x] ++ axisTail x i d).IsChain face ∧
    ([x] ++ axisTail x i d).getLast? =
      some (ofInt fun j => intCoord x j + if j = i then d else 0) := by
  let f : ℕ → Vertex := fun k =>
    ofInt fun j => intCoord x j + if j = i then Int.sign d * (k : ℤ) else 0
  have hf : [x] ++ axisTail x i d = (List.range (d.natAbs + 1)).map f := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.singleton_append]
    apply congrArg₂ List.cons
    · apply vertex_ext
      intro j
      change intCoord x j = intCoord x j + if j = i then Int.sign d * (0 : ℤ) else 0
      simp
    · unfold axisTail
      simp only [List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap, List.map_map]
      apply List.map_congr_left
      intro k hk
      apply vertex_ext
      intro j
      change intCoord x j + (if j = i then Int.sign d * ((k : ℤ) + 1) else 0) =
        intCoord x j + (if j = i then Int.sign d * ((k + 1 : ℕ) : ℤ) else 0)
      simp
  rw [hf]
  constructor
  · rw [List.isChain_map, List.isChain_range_succ]
    intro k hk
    refine ⟨i, ?_, ?_⟩
    · have hd : d ≠ 0 := by intro h; subst d; simp at hk
      change (intCoord x i + (if i = i then Int.sign d * (k : ℤ) else 0) -
        (intCoord x i + if i = i then Int.sign d * ((k + 1 : ℕ) : ℤ) else 0)).natAbs = 1
      simp only [ite_true, Nat.cast_add, Nat.cast_one]
      have he : intCoord x i + Int.sign d * (k : ℤ) -
          (intCoord x i + Int.sign d * ((k : ℤ) + 1)) = -Int.sign d := by ring
      rw [he, Int.natAbs_neg]
      rcases lt_or_gt_of_ne hd with hd | hd
      · simp [Int.sign_eq_neg_one_of_neg hd]
      · simp [Int.sign_eq_one_of_pos hd]
    · intro j hji
      change intCoord x j + (if j = i then Int.sign d * (k : ℤ) else 0) =
        intCoord x j + if j = i then Int.sign d * ((k + 1 : ℕ) : ℤ) else 0
      simp [hji]
  · simp only [List.getLast?_map, List.getLast?_range, Nat.add_sub_cancel,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Option.map_some]
    congr 1
    apply vertex_ext
    intro j
    change intCoord x j + (if j = i then Int.sign d * (d.natAbs : ℤ) else 0) =
      intCoord x j + if j = i then d else 0
    rw [Int.sign_mul_natAbs]

def arc (P : List Vertex) (x y : Vertex) : Prop :=
  P.IsChain face ∧ P.head? = some x ∧ P.getLast? = some y

theorem arc_glue {P Q : List Vertex} {x y z : Vertex}
    (hP : arc P x y) (hQ : arc Q y z) : arc (P.dropLast ++ Q) x z := by
  refine ⟨glue_chain hP.1 hQ.1 hP.2.2 hQ.2.1, ?_, ?_⟩
  · rcases P with _ | ⟨a, p⟩
    · simp [arc] at hP
    · cases p with
      | nil =>
        have ha : a = y := by simpa using hP.2.2
        have hx : a = x := by simpa using hP.2.1
        have hyx : y = x := ha.symm.trans hx
        simpa only [List.dropLast_singleton, List.nil_append, hyx] using hQ.2.1
      | cons b p => simpa only [List.dropLast_cons_cons, List.cons_append,
          List.head?_cons] using hP.2.1
  · simp only [List.getLast?_append, hQ.2.2, Option.some_or]

theorem arc_axis (x : Vertex) (i : Fin 3) (d : ℤ) :
    arc ([x] ++ axisTail x i d) x
      (ofInt fun j => intCoord x j + if j = i then d else 0) :=
  ⟨(axis_arc x i d).1, rfl, (axis_arc x i d).2⟩

theorem arc_extend {P : List Vertex} {x y : Vertex} (hP : arc P x y)
    (i : Fin 3) (d : ℤ) : arc (P ++ axisTail y i d) x
      (ofInt fun j => intCoord y j + if j = i then d else 0) := by
  have h := arc_glue hP (arc_axis y i d)
  have hp : P.dropLast ++ [y] = P := List.dropLast_append_getLast? _ (by simp [hP.2.2])
  rw [← List.append_assoc, hp] at h
  exact h

theorem refine_arc (x y : Vertex) : arc (refine x y) x y := by
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  have ha : (ofInt fun j => intCoord x j +
      if j = 0 then intCoord y 0 - intCoord x 0 else 0) = a := by
    apply vertex_ext
    intro j
    fin_cases j <;> simp [a, intCoord, ofInt] <;> omega
  have hb : (ofInt fun j => intCoord a j +
      if j = 1 then intCoord y 1 - intCoord x 1 else 0) = b := by
    apply vertex_ext
    intro j
    fin_cases j <;> simp [a, b, intCoord, ofInt] <;> omega
  have hy : (ofInt fun j => intCoord b j +
      if j = 2 then intCoord y 2 - intCoord x 2 else 0) = y := by
    apply vertex_ext
    intro j
    fin_cases j <;> simp [b, intCoord, ofInt] <;> omega
  have h0 := arc_axis x 0 (intCoord y 0 - intCoord x 0)
  rw [ha] at h0
  have h1 := arc_extend h0 1 (intCoord y 1 - intCoord x 1)
  rw [hb] at h1
  have h2 := arc_extend h1 2 (intCoord y 2 - intCoord x 2)
  rw [hy] at h2
  exact h2

theorem axisTail_length (x : Vertex) (i : Fin 3) (d : ℤ) :
    (axisTail x i d).length = d.natAbs := by
  simp [axisTail, List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap]

theorem refine_length (x y : Vertex) :
    (refine x y).length = 1 + (intCoord y 0 - intCoord x 0).natAbs +
      (intCoord y 1 - intCoord x 1).natAbs + (intCoord y 2 - intCoord x 2).natAbs := by
  simp only [refine, List.length_append, List.length_singleton, axisTail_length]

theorem segment_succ (n : ℕ) (b : ℕ → Vertex) :
    segment (n+1) b = (segment n b).dropLast ++ refine (b n) (b (n+1)) := by
  have he := (refine_arc (b n) (b (n+1))).2.2
  have hr : (refine (b n) (b (n+1))).dropLast ++ [b (n+1)] =
      refine (b n) (b (n+1)) := List.dropLast_append_getLast? _ (by simp [he])
  simp only [Routes.segment, List.range_succ, List.flatMap_append, List.flatMap_singleton,
    List.dropLast_concat, List.append_assoc, hr]

theorem segment_arc (n : ℕ) (b : ℕ → Vertex) : arc (segment n b) (b 0) (b n) := by
  induction n with
  | zero => simp [Routes.segment, arc]
  | succ n ih =>
    rw [segment_succ]
    exact arc_glue ih (refine_arc _ _)

theorem segment_dropLast_length (n : ℕ) (b : ℕ → Vertex)
    (h : ∀ s < n, (refine (b s) (b (s+1))).length ≤ 6) :
    (segment n b).dropLast.length ≤ 5*n := by
  simp only [Routes.segment, List.dropLast_concat]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
    have hn := h n (by omega)
    have hi := ih (fun s hs => h s (by omega))
    simp only [List.length_dropLast] at hn ⊢
    omega

theorem arc_translate {P : List Vertex} {x y : Vertex} (r : Vertex) (h : arc P x y) :
    arc (P.map (translate r)) (translate r x) (translate r y) := by
  refine ⟨List.isChain_map_of_isChain _ (fun _ _ hxy => face_translate r hxy) h.1, ?_, ?_⟩
  · simp only [List.head?_map, h.2.1, Option.map_some]
  · simp only [List.getLast?_map, h.2.2, Option.map_some]

theorem arc_dropLast_head {P : List Vertex} {x y : Vertex} (h : arc P x y) (hne : x ≠ y) :
    P.dropLast.head? = some x := by
  cases P with
  | nil => simp [arc] at h
  | cons a p =>
    cases p with
    | nil =>
      have ha : a = x := by simpa using h.2.1
      have hy : a = y := by simpa using h.2.2
      exact (hne (ha.symm.trans hy)).elim
    | cons b p => simpa only [List.dropLast_cons_cons, List.head?_cons] using h.2.1

theorem closed_of_arc {P : List Vertex} {a : Vertex} (h : arc (P ++ [a]) a a) : closed P := by
  intro i hi
  have hj : i+1 < (P ++ [a]).length := by simp only [List.length_append, List.length_singleton]; omega
  have hi' : i < (P ++ [a]).length := by omega
  have hf := (List.isChain_iff_getElem.mp h.1) i hj
  have hf' : face (atCell (P ++ [a]) i) (atCell (P ++ [a]) (i+1)) := by
    simpa only [atCell, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj,
      Option.getD_some] using hf
  have he : atCell (P ++ [a]) i = atCell P i := by
    simp only [atCell, List.getElem?_append_left hi]
  rw [he] at hf'
  by_cases hs : i+1 < P.length
  · have hm : (i+1) % P.length = i+1 := Nat.mod_eq_of_lt hs
    simpa only [hm, atCell, List.getElem?_append_left hs] using hf'
  · have hs' : i+1 = P.length := by omega
    have hp : P ≠ [] := by intro hp; simp [hp] at hi
    have hh : P.head? = some a := by
      have ht := h.2.1
      rwa [List.head?_append_of_ne_nil _ hp] at ht
    obtain ⟨p, rfl⟩ := List.head?_eq_some_iff.mp hh
    simpa [hs', atCell, List.getElem?_append_right, Nat.mod_self] using hf'

end SFLean.Full.Routes.Fix.Reuse.RTW045
