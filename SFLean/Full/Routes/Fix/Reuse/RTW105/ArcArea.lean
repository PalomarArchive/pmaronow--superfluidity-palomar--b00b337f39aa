module

-- Reused proof work from RTW105.
public import SFLean.Full.Routes.Fix.Reuse.RTW105.Walks

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.Routes.Fix.Reuse.RTW105

def edgeArea (a b : Vertex) : ℝ :=
  (intCoord a 0 : ℝ) * ((intCoord b 1 : ℝ)-(intCoord a 1 : ℝ))

@[simp] theorem arcArea_nil : arcArea [] = 0 := rfl
@[simp] theorem arcArea_singleton (a : Vertex) : arcArea [a] = 0 := by simp [arcArea]

theorem arcArea_cons (a b : Vertex) (L : List Vertex) :
    arcArea (a :: b :: L) = edgeArea a b + arcArea (b :: L) := by
  simp [arcArea, edgeArea]

theorem arcArea_append (P Q : List Vertex) :
    arcArea (P ++ Q) = arcArea P + arcArea Q +
      (P.getLast?.bind fun a => Q.head?.map (edgeArea a)).getD 0 := by
  induction P with
  | nil => simp
  | cons a P ih =>
    cases P with
    | nil => cases Q <;> simp [arcArea_cons, add_comm]
    | cons b P =>
      simp only [List.cons_append, arcArea_cons, List.getLast?_cons_cons]
      simp only [List.cons_append] at ih
      rw [ih]
      ring

theorem edgeArea_reverse {a b : Vertex} (h : face a b) : edgeArea b a = -edgeArea a b := by
  rcases h with ⟨i, _, hi⟩
  by_cases h0 : i = 0
  · have hy : intCoord a 1 = intCoord b 1 := hi 1 (by subst i; decide)
    simp [edgeArea, hy]
  · have hx : intCoord a 0 = intCoord b 0 := hi 0 (Ne.symm h0)
    simp only [edgeArea, hx]
    ring

theorem arcArea_reverse {P : List Vertex} (hp : P.IsChain face) :
    arcArea P.reverse = -arcArea P := by
  induction P with
  | nil => simp
  | cons a P ih =>
    cases P with
    | nil => simp
    | cons b P =>
      rw [List.reverse_cons, arcArea_append, ih hp.tail, arcArea_cons,
        arcArea_singleton]
      simp only [List.getLast?_reverse, List.head?_cons, Option.bind_some,
        Option.map_some, Option.getD_some]
      rw [edgeArea_reverse hp.rel]
      ring

theorem arcArea_context {A Q : List Vertex} {a b : Vertex}
    (ha : A.head? = some a) (hb : A.getLast? = some b)
    (hqa : Q.head? = some a) (hqb : Q.getLast? = some b) (L R : List Vertex) :
    arcArea (L ++ Q ++ R)-arcArea (L ++ A ++ R) = arcArea Q-arcArea A := by
  simp only [arcArea_append, List.getLast?_append, ha, hb, hqa, hqb, Option.or_some,
    Option.bind_some]
  ring

theorem atCell_getElem {P : List Vertex} {i : ℕ} (hi : i < P.length) :
    atCell P i = P[i] := by simp [atCell, List.getElem?_eq_getElem hi]

theorem atCell_append_left (P Q : List Vertex) (i : ℕ) (hi : i < P.length) :
    atCell (P ++ Q) i = atCell P i := by
  simp only [atCell, List.getElem?_append, if_pos hi]

theorem closed_repeat {P : List Vertex} {a : Vertex}
    (hp : (P ++ [a]).IsChain face) (ha : (P ++ [a]).head? = some a) :
    closed P ∧ area P = arcArea (P ++ [a]) := by
  cases P with
  | nil => simp [closed, area, edges]
  | cons b P =>
    have hba : b = a := by simpa using ha
    subst b
    refine ⟨?_, ?_⟩
    · intro i hi
      have hwalk := (openWalk_iff_chain _).mpr hp
      have he := hwalk i (by simp only [List.length_append, List.length_singleton]; omega)
      rw [atCell_append_left _ _ _ hi] at he
      by_cases hj : i+1 < (a :: P).length
      · rw [atCell_append_left _ _ _ hj] at he
        simpa only [Nat.mod_eq_of_lt hj] using he
      · have hj' : i+1 = (a :: P).length := by omega
        simpa [atCell, List.getElem?_append, hj', List.length_cons] using he
    · have hz : ((a :: P) ++ [a]).zip (P ++ [a]) = (a :: P).zip (P ++ [a]) := by
        simpa using (List.zip_append (l₁ := a :: P) (l₂ := P ++ [a])
          (r₁ := [a]) (r₂ := []) (by simp))
      simp only [List.cons_append] at hz
      simpa only [area, edges, arcArea, edgeArea, List.drop_one, List.tail_cons, List.cons_append,
        List.take_succ_cons, List.take_zero, List.nil_append] using
        congrArg (fun E : List (Vertex × Vertex) =>
          (E.map fun e => edgeArea e.1 e.2).sum) hz.symm

theorem closed_difference (hiso : AreaIsoperimetricStatement)
    {A Q : List Vertex} {a b : Vertex} (hA : A.IsChain face) (hQ : Q.IsChain face)
    (ha : A.head? = some a) (hb : A.getLast? = some b)
    (hqa : Q.head? = some a) (hqb : Q.getLast? = some b) (m : ℕ)
    (hAlen : A.length ≤ 6*m+1) (hQlen : Q.length ≤ 26*m) :
    |arcArea Q-arcArea A| ≤ 64*(m:ℝ)^2 := by
  let P := A.dropLast ++ Q.reverse.dropLast
  have hr : Q.reverse.IsChain face := List.isChain_reverse.mpr (hQ.imp (fun _ _ => face_symm))
  have hj := join_chain hA hr hb (by simpa using hqb)
  obtain ⟨v, hv⟩ := List.getLast?_eq_some_iff.mp (show Q.reverse.getLast? = some a by simpa using hqa)
  have he : P ++ [a] = A.dropLast ++ Q.reverse := by simp [P, hv, List.append_assoc]
  have hc := closed_repeat (he ▸ hj.1) (by rw [he, hj.2.1, ha])
  have harea : area P = arcArea A-arcArea Q := by
    rw [hc.2, he]
    have hjoin : arcArea (A.dropLast ++ Q.reverse) = arcArea A + arcArea Q.reverse := by
      obtain ⟨u, hu⟩ := List.getLast?_eq_some_iff.mp hb
      simp only [hu, List.dropLast_concat, arcArea_append, List.getLast?_reverse,
        List.head?_reverse, hqb, List.head?_cons, Option.map_some, Option.bind_some,
        arcArea_singleton, add_zero]
      ring
    rw [hjoin, arcArea_reverse hQ]
    ring
  have hplen : P.length ≤ 32*m := by
    have hApos : 0 < A.length := by cases A <;> simp_all
    have hQpos : 0 < Q.length := by cases Q <;> simp_all
    simp only [P, List.length_append, List.length_dropLast, List.length_reverse]
    omega
  have hlen : (P.length:ℝ) ≤ 32*(m:ℝ) := by exact_mod_cast hplen
  have hi := hiso P hc.1
  rw [harea, abs_sub_comm] at hi
  nlinarith [sq_nonneg ((P.length:ℝ)-32*(m:ℝ))]

end SFLean.Full.Routes.Fix.Reuse.RTW105
