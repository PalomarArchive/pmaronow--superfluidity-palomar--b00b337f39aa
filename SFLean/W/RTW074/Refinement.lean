module

public import SFLean.W.RTW074.WalkFacts

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW074
open SFLean.Full.Routes

def axisPoint (x : Vertex) (i : Fin 3) (d : ℤ) (k : ℕ) : Vertex :=
  ofInt fun j => intCoord x j + if j = i then Int.sign d * (k : ℤ) else 0

theorem axisPoint_zero (x : Vertex) (i : Fin 3) (d : ℤ) : axisPoint x i d 0 = x := by
  apply vertexEquiv.injective
  funext j
  change intCoord x j + (if j = i then Int.sign d * (0 : ℤ) else 0) = intCoord x j
  simp

theorem axisArc_map (x : Vertex) (i : Fin 3) (d : ℤ) :
    x :: axisTail x i d = (List.range (d.natAbs + 1)).map (axisPoint x i d) := by
  rw [List.range_succ_eq_map, List.map_cons, axisPoint_zero]
  congr 1
  simp only [axisTail, bind_pure_comp]
  change ((List.range d.natAbs).map (fun k : ℕ => (k : ℤ))).map
    (fun k : ℤ => ofInt fun j => intCoord x j + if j = i then Int.sign d * (k + 1) else 0) = _
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro k _
  apply vertexEquiv.injective
  funext j
  change intCoord x j + (if j = i then Int.sign d * ((k : ℤ) + 1) else 0) =
    intCoord x j + (if j = i then Int.sign d * ((k + 1 : ℕ) : ℤ) else 0)
  simp

theorem axisArc_walk (x : Vertex) (i : Fin 3) (d : ℤ) :
    openWalk (x :: axisTail x i d) := by
  rw [axisArc_map]
  apply openWalk_iff_chain.mpr
  apply List.isChain_iff_getElem.mpr
  intro k hk
  simp only [List.length_map, List.length_range] at hk
  simp only [List.getElem_map, List.getElem_range]
  have hd : d ≠ 0 := by intro he; simp only [he, Int.natAbs_zero] at hk; omega
  refine ⟨i, ?_, ?_⟩
  · change (intCoord (axisPoint x i d k) i - intCoord (axisPoint x i d (k + 1)) i).natAbs = 1
    have hcoord : ∀ t, intCoord (axisPoint x i d t) i = intCoord x i + Int.sign d * (t : ℤ) := by
      intro t
      simp [axisPoint, intCoord, ofInt]
    rw [hcoord k, hcoord (k + 1)]
    simp only [Nat.cast_add, Nat.cast_one]
    have he : intCoord x i + Int.sign d * (k : ℤ) -
        (intCoord x i + Int.sign d * ((k : ℤ) + 1)) = -Int.sign d := by ring
    rw [he, Int.natAbs_neg, Int.natAbs_sign_of_ne_zero hd]
  · intro j hji
    simp only [axisPoint, ofInt, if_neg hji]
    rfl

theorem axisArc_last (x : Vertex) (i : Fin 3) (d : ℤ) :
    (x :: axisTail x i d).getLast? =
      some (ofInt fun j => intCoord x j + if j = i then d else 0) := by
  rw [axisArc_map, List.getLast?_map, List.getLast?_range]
  simp only [Nat.add_eq_zero_iff, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel,
    Option.map_some]
  congr 1
  apply vertexEquiv.injective
  funext j
  simp only [axisPoint, vertexEquiv, ofInt, intCoord, Int.sign_mul_natAbs]

theorem join_walks {U V : List Vertex} {a p b : Vertex}
    (hU : openWalk U) (hV : openWalk V) (ha : U.head? = some a)
    (hp : U.getLast? = some p) (hp' : V.head? = some p) (hb : V.getLast? = some b) :
    openWalk (U.dropLast ++ V) ∧ (U.dropLast ++ V).head? = some a ∧
      (U.dropLast ++ V).getLast? = some b := by
  obtain ⟨U', rfl⟩ := List.getLast?_eq_some_iff.mp hp
  obtain ⟨V', rfl⟩ := List.head?_eq_some_iff.mp hp'
  simp only [List.dropLast_concat]
  refine ⟨openWalk_iff_chain.mpr ?_, ?_, ?_⟩
  · simpa only [List.append_assoc, List.singleton_append] using
      (openWalk_iff_chain.mp hU).append_overlap (openWalk_iff_chain.mp hV) (by simp)
  · simpa only [List.head?_append, List.head?_cons] using ha
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact hb

theorem join_eq {U V : List Vertex} {p : Vertex}
    (hp : U.getLast? = some p) (hp' : V.head? = some p) :
    U.dropLast ++ V = U ++ V.tail := by
  obtain ⟨U', rfl⟩ := List.getLast?_eq_some_iff.mp hp
  obtain ⟨V', rfl⟩ := List.head?_eq_some_iff.mp hp'
  simp only [List.dropLast_concat, List.tail_cons, List.append_assoc, List.singleton_append]

theorem refine_spec (x y : Vertex) :
    openWalk (refine x y) ∧ (refine x y).head? = some x ∧ (refine x y).getLast? = some y := by
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  let U := x :: axisTail x 0 (intCoord y 0 - intCoord x 0)
  let V := a :: axisTail a 1 (intCoord y 1 - intCoord x 1)
  let T := b :: axisTail b 2 (intCoord y 2 - intCoord x 2)
  have hUa : U.getLast? = some a := by
    rw [axisArc_last]
    congr 1
    apply vertexEquiv.injective
    funext j
    change (intCoord x j + if j = 0 then intCoord y 0 - intCoord x 0 else 0) =
      ![intCoord y 0, intCoord x 1, intCoord x 2] j
    fin_cases j <;> simp <;> omega
  have hVb : V.getLast? = some b := by
    rw [axisArc_last]
    congr 1
    apply vertexEquiv.injective
    funext j
    change (intCoord a j + if j = 1 then intCoord y 1 - intCoord x 1 else 0) =
      ![intCoord y 0, intCoord y 1, intCoord x 2] j
    fin_cases j <;> simp [a, intCoord, ofInt] <;> omega
  have hTy : T.getLast? = some y := by
    rw [axisArc_last]
    congr 1
    apply vertexEquiv.injective
    funext j
    change (intCoord b j + if j = 2 then intCoord y 2 - intCoord x 2 else 0) = intCoord y j
    fin_cases j <;> simp [b, intCoord, ofInt] <;> omega
  have hUV := join_walks (axisArc_walk x 0 _) (axisArc_walk a 1 _) rfl hUa rfl hVb
  have hUVT := join_walks hUV.1 (axisArc_walk b 2 _) hUV.2.1 hUV.2.2 rfl hTy
  rw [join_eq hUV.2.2 rfl, join_eq hUa rfl] at hUVT
  simpa only [refine, U, V, T, List.tail_cons, List.cons_append,
    List.nil_append, List.singleton_append] using hUVT

end SFLean.Full.W.RTW074
