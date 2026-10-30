module

public import SFLean.Full.Routes.Skeletons
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Range
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RTW043

open SFLean.Full.Routes

theorem vertex_ext {x y : Vertex} (h : ∀ i, intCoord x i = intCoord y i) : x = y := by
  cases x
  cases y
  exact congrArg Cell.mk (funext h)

def smallStep (x y : Vertex) : Prop :=
  ∀ i, intCoord y i - intCoord x i = -1 ∨
    intCoord y i - intCoord x i = 0 ∨ intCoord y i - intCoord x i = 1

def axisPoint (x : Vertex) (j : Fin 3) (d : ℤ) : Vertex :=
  ofInt fun i => intCoord x i + if i = j then d else 0

theorem axisPoint_zero (x : Vertex) (j : Fin 3) : axisPoint x j 0 = x := by
  have h : (fun i : Fin 3 => intCoord x i + if i = j then (0 : ℤ) else 0) =
      (fun i => intCoord x i) := by funext i; simp
  rw [axisPoint, h]
  cases x
  rfl

theorem intCoord_axisPoint (x : Vertex) (j i : Fin 3) (d : ℤ) :
    intCoord (axisPoint x j d) i = intCoord x i + if i = j then d else 0 := rfl

theorem axisPoint_small (x : Vertex) (j : Fin 3) (d e : ℤ)
    (h : e - d = -1 ∨ e - d = 0 ∨ e - d = 1) :
    smallStep (axisPoint x j d) (axisPoint x j e) := by
  intro i
  simp only [intCoord_axisPoint]
  by_cases hi : i = j
  · simp only [ite_eq_left hi]
    omega
  · simp [hi]

theorem axisTail_eq_map (x : Vertex) (j : Fin 3) (d : ℤ) :
    axisTail x j d = (List.range d.natAbs).map
      (fun k : ℕ => axisPoint x j (Int.sign d * ((k : ℤ) + 1))) := by
  change ((List.range d.natAbs).flatMap (fun k : ℕ => [(k : ℤ)])).map
      (fun k : ℤ => axisPoint x j (Int.sign d * (k+1))) = _
  rw [← List.map_eq_flatMap, List.map_map]
  rfl

theorem axisPath_eq_map (x : Vertex) (j : Fin 3) (d : ℤ) :
    x :: axisTail x j d = (List.range (d.natAbs + 1)).map
      (fun k : ℕ => axisPoint x j (Int.sign d * (k : ℤ))) := by
  rw [axisTail_eq_map, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, Nat.cast_zero,
    mul_zero, axisPoint_zero, Nat.cast_succ]

theorem axisTail_chain (x : Vertex) (j : Fin 3) (d : ℤ) :
    (x :: axisTail x j d).IsChain smallStep := by
  rw [axisPath_eq_map, List.isChain_map, List.isChain_range_succ]
  intro k hk
  apply axisPoint_small
  have he : Int.sign d * ((k.succ : ℕ) : ℤ) - Int.sign d * (k : ℤ) = Int.sign d := by
    simp [Nat.cast_add, mul_add]
  rw [he]
  rcases lt_trichotomy d 0 with hd | hd | hd
  · exact Or.inl (Int.sign_eq_neg_one_of_neg hd)
  · simp [hd]
  · exact Or.inr (Or.inr (Int.sign_eq_one_of_pos hd))

theorem axisTail_last (x : Vertex) (j : Fin 3) (d : ℤ) :
    (x :: axisTail x j d).getLast? = some (axisPoint x j d) := by
  rw [axisPath_eq_map, List.getLast?_map, List.getLast?_range]
  simp only [show d.natAbs + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel,
    Option.map_some, Int.sign_mul_natAbs]

theorem join_chain {P Q : List Vertex} {y : Vertex}
    (hP : P.IsChain smallStep) (hQ : Q.IsChain smallStep)
    (hl : P.getLast? = some y) (hh : Q.head? = some y) :
    (P.dropLast ++ Q).IsChain smallStep := by
  obtain ⟨T, rfl⟩ := List.head?_eq_some_iff.mp hh
  apply List.isChain_split.mpr
  constructor
  · rw [List.dropLast_append_getLast? y (by simp [hl])]
    exact hP
  · exact hQ

theorem append_axis_chain {P : List Vertex} {x : Vertex}
    (hP : P.IsChain smallStep) (hl : P.getLast? = some x)
    (j : Fin 3) (d : ℤ) : (P ++ axisTail x j d).IsChain smallStep := by
  have h := join_chain hP (axisTail_chain x j d) hl rfl
  have heq : P.dropLast ++ (x :: axisTail x j d) = P ++ axisTail x j d := by
    rw [← List.singleton_append, ← List.append_assoc,
      List.dropLast_append_getLast? x (by simp [hl])]
  rwa [heq] at h

theorem append_axis_last {P : List Vertex} {x : Vertex}
    (hl : P.getLast? = some x) (j : Fin 3) (d : ℤ) :
    (P ++ axisTail x j d).getLast? = some (axisPoint x j d) := by
  have h := axisTail_last x j d
  change ([x] ++ axisTail x j d).getLast? = _ at h
  simpa only [List.getLast?_append, List.getLast?_singleton, hl] using h

theorem refine_path (x y : Vertex) :
    (refine x y).IsChain smallStep ∧ (refine x y).head? = some x ∧
      (refine x y).getLast? = some y := by
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  have ha : axisPoint x 0 (intCoord y 0 - intCoord x 0) = a := by
    apply vertex_ext
    intro i
    rw [intCoord_axisPoint]
    fin_cases i <;> simp [a, intCoord, ofInt] <;> omega
  have hb : axisPoint a 1 (intCoord y 1 - intCoord x 1) = b := by
    apply vertex_ext
    intro i
    rw [intCoord_axisPoint]
    fin_cases i <;> simp [a, b, intCoord, ofInt] <;> omega
  have hy : axisPoint b 2 (intCoord y 2 - intCoord x 2) = y := by
    apply vertex_ext
    intro i
    rw [intCoord_axisPoint]
    fin_cases i <;> simp [b, intCoord, ofInt] <;> omega
  have h0 := append_axis_chain (P := [x]) (x := x) (by simp) rfl 0
    (intCoord y 0 - intCoord x 0)
  have l0 := append_axis_last (P := [x]) (x := x) rfl 0 (intCoord y 0 - intCoord x 0)
  rw [ha] at l0
  have h1 := append_axis_chain h0 l0 1 (intCoord y 1 - intCoord x 1)
  have l1 := append_axis_last l0 1 (intCoord y 1 - intCoord x 1)
  rw [hb] at l1
  have h2 := append_axis_chain h1 l1 2 (intCoord y 2 - intCoord x 2)
  have l2 := append_axis_last l1 2 (intCoord y 2 - intCoord x 2)
  rw [hy] at l2
  exact ⟨h2, by simp [refine], l2⟩

theorem join_head {P Q : List Vertex} {x y : Vertex}
    (hl : P.getLast? = some y) (hhP : P.head? = some x) (hhQ : Q.head? = some y) :
    (P.dropLast ++ Q).head? = some x := by
  calc
    (P.dropLast ++ Q).head? = (P.dropLast ++ [y]).head? := by
      simp only [List.head?_append, hhQ, List.head?_singleton]
    _ = some x := by
      rw [List.dropLast_append_getLast? y (by simp [hl])]
      exact hhP

theorem segment_succ (n : ℕ) (b : ℕ → Vertex) :
    SFLean.Full.Routes.segment (n+1) b =
      (SFLean.Full.Routes.segment n b).dropLast ++ refine (b n) (b (n+1)) := by
  simp only [SFLean.Full.Routes.segment, List.range_succ, List.flatMap_append,
    List.flatMap_singleton, List.dropLast_concat, List.append_assoc]
  rw [List.dropLast_append_getLast? (b (n+1))
    (by simp [(refine_path (b n) (b (n+1))).2.2])]

theorem segment_path (n : ℕ) (b : ℕ → Vertex) :
    (SFLean.Full.Routes.segment n b).IsChain smallStep ∧
      (SFLean.Full.Routes.segment n b).head? = some (b 0) ∧
      (SFLean.Full.Routes.segment n b).getLast? = some (b n) := by
  induction n with
  | zero => simp [SFLean.Full.Routes.segment]
  | succ n ih =>
    rw [segment_succ]
    have hr := refine_path (b n) (b (n+1))
    refine ⟨join_chain ih.1 hr.1 ih.2.2 hr.2.1,
      join_head ih.2.2 ih.2.1 hr.2.1, ?_⟩
    simp only [List.getLast?_append, hr.2.2, Option.some_or]

end SFLean.Full.W.RTW043
