module

-- Reused proof work from RTW105.
public import SFLean.Full.Routes.Fix.Reuse.RTW105.Lattice
public import Mathlib.Data.List.Range

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.Routes.Fix.Reuse.RTW105

@[simp] theorem intCoord_ofInt (f : Fin 3 → ℤ) (i : Fin 3) :
    intCoord (ofInt f) i = f i := rfl

theorem vertex_ext {x y : Vertex} (h : ∀ i, intCoord x i = intCoord y i) : x = y := by
  cases x
  cases y
  congr 1
  exact funext h

theorem merge_chain {P Q : List Vertex} {a : Vertex}
    (hp : P.IsChain face) (hq : Q.IsChain face)
    (ha : P.getLast? = some a) (hb : Q.head? = some a) :
    (P ++ Q.tail).IsChain face ∧
      (P ++ Q.tail).head? = P.head? ∧ (P ++ Q.tail).getLast? = Q.getLast? := by
  obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp ha
  obtain ⟨v, rfl⟩ := List.head?_eq_some_iff.mp hb
  refine ⟨?_, ?_, ?_⟩
  · simpa [List.append_assoc] using hp.append_overlap hq (by simp : [a] ≠ [])
  · cases u <;> simp
  · cases v with
    | nil => simp
    | cons b v =>
      simp only [List.tail_cons, List.getLast?_append_of_ne_nil _ (by simp : b :: v ≠ []),
        List.getLast?_cons_cons]

theorem join_chain {P Q : List Vertex} {a : Vertex}
    (hp : P.IsChain face) (hq : Q.IsChain face)
    (ha : P.getLast? = some a) (hb : Q.head? = some a) :
    (P.dropLast ++ Q).IsChain face ∧
      (P.dropLast ++ Q).head? = P.head? ∧ (P.dropLast ++ Q).getLast? = Q.getLast? := by
  obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp ha
  obtain ⟨v, rfl⟩ := List.head?_eq_some_iff.mp hb
  simpa only [List.dropLast_concat, List.tail_cons, List.append_assoc, List.singleton_append]
    using merge_chain (a := a) hp hq (by simp) (by simp)

def axisPoint (x : Vertex) (i : Fin 3) (s : ℤ) : Vertex :=
  ofInt fun j => intCoord x j + if j = i then s else 0

theorem axisPoint_zero (x : Vertex) (i : Fin 3) : axisPoint x i 0 = x := by
  apply vertex_ext
  intro j
  simp only [axisPoint, intCoord_ofInt, ite_self, add_zero]

theorem axisPoint_face (x : Vertex) (i : Fin 3) (s t : ℤ)
    (h : (s-t).natAbs = 1) : face (axisPoint x i s) (axisPoint x i t) := by
  refine ⟨i, ?_, ?_⟩
  · change (intCoord (axisPoint x i s) i - intCoord (axisPoint x i t) i).natAbs = 1
    simpa only [axisPoint, intCoord_ofInt, if_true, add_sub_add_left_eq_sub] using h
  · intro j hji
    change intCoord (axisPoint x i s) j = intCoord (axisPoint x i t) j
    simp only [axisPoint, intCoord_ofInt, if_neg hji]

theorem axis_walk (x : Vertex) (i : Fin 3) (d : ℤ) :
    ([x] ++ axisTail x i d).IsChain face ∧
      ([x] ++ axisTail x i d).head? = some x ∧
      ([x] ++ axisTail x i d).getLast? = some (axisPoint x i d) := by
  have heq : [x] ++ axisTail x i d =
      (List.range (d.natAbs+1)).map (fun k : ℕ => axisPoint x i (d.sign*(k:ℤ))) := by
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_apply, Nat.cast_zero, mul_zero,
      axisPoint_zero, axisTail, List.singleton_append, bind_pure_comp]
    change x :: List.map _ ((List.range d.natAbs).map (fun k : ℕ => (k : ℤ))) = _
    simp only [List.map_map, Function.comp_apply]
    congr 1
  rw [heq]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.isChain_map, List.isChain_range]
    intro m hm
    apply axisPoint_face
    have hd : d ≠ 0 := by intro hd; subst d; simp at hm
    have he : d.sign*(m:ℤ)-d.sign*((m+1:ℕ):ℤ) = -d.sign := by push_cast; ring
    change (d.sign*(m:ℤ)-d.sign*((m+1:ℕ):ℤ)).natAbs = 1
    rw [he, Int.natAbs_neg, Int.natAbs_sign, if_neg hd]
  · simp [List.range_succ_eq_map, axisPoint_zero]
  · simp only [List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat,
      Int.sign_mul_natAbs]

theorem refine_spec (x y : Vertex) :
    (refine x y).IsChain face ∧ (refine x y).head? = some x ∧
      (refine x y).getLast? = some y := by
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  have ha : axisPoint x 0 (intCoord y 0-intCoord x 0) = a := by
    apply vertex_ext
    intro j
    fin_cases j <;> simp [axisPoint, a]
  have hb : axisPoint a 1 (intCoord y 1-intCoord x 1) = b := by
    apply vertex_ext
    intro j
    fin_cases j <;> simp [axisPoint, a, b]
  have hy : axisPoint b 2 (intCoord y 2-intCoord x 2) = y := by
    apply vertex_ext
    intro j
    fin_cases j <;> simp [axisPoint, a, b]
  have h0 := axis_walk x 0 (intCoord y 0-intCoord x 0)
  have h1 := axis_walk a 1 (intCoord y 1-intCoord x 1)
  have h2 := axis_walk b 2 (intCoord y 2-intCoord x 2)
  have h01 := merge_chain h0.1 h1.1 (h0.2.2.trans (congrArg some ha)) h1.2.1
  have h012 := merge_chain h01.1 h2.1
    (h01.2.2.trans (h1.2.2.trans (congrArg some hb))) h2.2.1
  refine ⟨?_, ?_, ?_⟩
  · simpa [refine, a, b, List.append_assoc] using h012.1
  · simpa [refine, a, b, List.append_assoc] using h012.2.1.trans (h01.2.1.trans h0.2.1)
  · simpa [refine, a, b, List.append_assoc] using
      h012.2.2.trans (h2.2.2.trans (congrArg some hy))

theorem segment_spec (n : ℕ) (f : ℕ → Vertex) :
    (segment n f).IsChain face ∧ (segment n f).head? = some (f 0) ∧
      (segment n f).getLast? = some (f n) := by
  induction n with
  | zero => simp [SFLean.Full.Routes.segment]
  | succ n ih =>
    have he : segment (n+1) f = (segment n f).dropLast ++ refine (f n) (f (n+1)) := by
      simp [SFLean.Full.Routes.segment, List.range_succ, List.flatMap_append, List.append_assoc]
      obtain ⟨v, hv⟩ := List.getLast?_eq_some_iff.mp (refine_spec (f n) (f (n+1))).2.2
      simp [hv]
    rw [he]
    have hr := refine_spec (f n) (f (n+1))
    have h := join_chain ih.1 hr.1 ih.2.2 hr.2.1
    exact ⟨h.1, h.2.1.trans ih.2.1, h.2.2.trans hr.2.2⟩

theorem translate_face (z : Vertex) {x y : Vertex} (h : face x y) :
    face (translate z x) (translate z y) := by
  rcases h with ⟨i, hi, hj⟩
  refine ⟨i, ?_, ?_⟩
  · change (intCoord (translate z x) i-intCoord (translate z y) i).natAbs = 1
    change (intCoord x i-intCoord y i).natAbs = 1 at hi
    simpa only [translate, intCoord_ofInt, add_sub_add_left_eq_sub] using hi
  · intro j hji
    change intCoord (translate z x) j = intCoord (translate z y) j
    simp only [translate, intCoord_ofInt]
    rw [show intCoord x j = intCoord y j from hj j hji]

end SFLean.Full.Routes.Fix.Reuse.RTW105
