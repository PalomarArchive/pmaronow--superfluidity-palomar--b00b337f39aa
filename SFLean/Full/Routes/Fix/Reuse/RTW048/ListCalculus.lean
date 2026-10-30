module

-- Reused proof work from RTW048.
public import SFLean.Full.Routes.Skeletons
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SFLean.Full.Routes.Fix.Reuse.RTW048
open SFLean.Full.Routes

def lineSum (f : Vertex → Vertex → ℝ) : Vertex → List Vertex → ℝ
  | _, [] => 0
  | x, y :: ys => f x y + lineSum f y ys

theorem lineSum_append (f : Vertex → Vertex → ℝ) (x : Vertex)
    (P Q : List Vertex) :
    lineSum f x (P ++ Q) = lineSum f x P + lineSum f (P.getLastD x) Q := by
  induction P generalizing x with
  | nil => simp [lineSum]
  | cons y ys ih =>
    simpa only [List.cons_append, lineSum, List.getLastD_cons, add_assoc] using
      congrArg (f x y + ·) (ih y)

def areaEdge (x y : Vertex) : ℝ :=
  (intCoord x 0 : ℝ) * ((intCoord y 1 : ℝ) - (intCoord x 1 : ℝ))

@[simp] theorem areaEdge_self (x : Vertex) : areaEdge x x = 0 := by
  simp [areaEdge]

theorem zip_sum (f : Vertex → Vertex → ℝ) (P : List Vertex) (x z : Vertex) :
    (((x :: P).zip (P ++ [z])).map fun e => f e.1 e.2).sum =
      lineSum f x (P ++ [z]) := by
  induction P generalizing x with
  | nil => simp [lineSum]
  | cons y ys ih => simpa [lineSum] using congrArg (f x y + ·) (ih y)

theorem area_eq_lineSum (P : List Vertex) (x : Vertex) (hx : P.headD x = x) :
    area P = lineSum areaEdge x (P ++ [x]) := by
  cases P with
  | nil => simp [area, edges, lineSum]
  | cons y ys =>
    have hy : y = x := hx
    subst y
    simpa [area, edges, lineSum, areaEdge] using zip_sum areaEdge ys x x

theorem lineSum_glue (f : Vertex → Vertex → ℝ) (x y : Vertex)
    (P Q : List Vertex) (hp : P ≠ []) (hl : P.getLastD x = y)
    (hq : Q ≠ []) (hh : Q.headD y = y) (hd : f y y = 0) :
    lineSum f x (P.dropLast ++ Q) = lineSum f x P + lineSum f y Q := by
  cases Q with
  | nil => exact (hq rfl).elim
  | cons a as =>
    have ha : a = y := hh
    subst a
    have hP : P.dropLast ++ [y] = P := by
      rw [← hl]
      induction P using List.reverseRecOn with
      | nil => exact (hp rfl).elim
      | append_singleton as a ih => simp
    rw [show P.dropLast ++ y :: as = P ++ as by
      rw [← hP]; simp]
    rw [lineSum_append, hl]
    simp [lineSum, hd]

@[simp] theorem intCoord_ofInt (v : Fin 3 → ℤ) (i : Fin 3) :
    intCoord (ofInt v) i = v i := rfl

def axisPoint (x : Vertex) (i : Fin 3) (a : ℤ) (k : ℕ) : Vertex :=
  ofInt fun j => intCoord x j + if j = i then a * (k : ℤ) else 0

@[simp] theorem axisPoint_zero (x : Vertex) (i : Fin 3) (a : ℤ) :
    axisPoint x i a 0 = x := by
  unfold axisPoint
  simp only [Nat.cast_zero, mul_zero, ite_self, add_zero]
  rfl

theorem axisPoint_edge (x : Vertex) (i : Fin 3) (a : ℤ) (k : ℕ) :
    areaEdge (axisPoint x i a k) (axisPoint x i a (k+1)) =
      if i = 1 then (intCoord x 0 : ℝ) * a else 0 := by
  fin_cases i
  · simp [areaEdge, axisPoint]
  · norm_num only [areaEdge, axisPoint, intCoord_ofInt, Fin.reduceEq,
      ite_true, ite_false, add_zero]
    push_cast
    ring
  · simp [areaEdge, axisPoint]

theorem axisRun_last (x : Vertex) (i : Fin 3) (a : ℤ) (m : ℕ) :
    ((List.range m).map fun k => axisPoint x i a (k+1)).getLastD x =
      axisPoint x i a m := by
  cases m with
  | zero => simp
  | succ m => simp [List.range_succ]

theorem axisRun_sum (x : Vertex) (i : Fin 3) (a : ℤ) (m : ℕ) :
    lineSum areaEdge x ((List.range m).map fun k => axisPoint x i a (k+1)) =
      if i = 1 then (intCoord x 0 : ℝ) * a * m else 0 := by
  induction m with
  | zero => simp [lineSum]
  | succ m ih =>
    rw [List.range_succ, List.map_append, lineSum_append, axisRun_last, ih]
    simp only [List.map_cons, List.map_nil, lineSum, add_zero, axisPoint_edge]
    split_ifs <;> push_cast <;> ring

theorem axisTail_last (x : Vertex) (i : Fin 3) (d : ℤ) :
    (axisTail x i d).getLastD x = ofInt (fun j =>
      intCoord x j + if j = i then d else 0) := by
  have he : axisTail x i d = (List.range d.natAbs).map
      (fun k => axisPoint x i d.sign (k+1)) := by
    unfold axisTail
    change ((List.range d.natAbs).flatMap (fun k : ℕ => [(k : ℤ)])).map
      (fun k => ofInt fun j => intCoord x j + if j = i then d.sign * (k+1) else 0) = _
    simp only [← List.map_eq_flatMap]
    rw [List.map_map]
    congr 1
  rw [he]
  rw [axisRun_last]
  simp only [axisPoint, Int.sign_mul_natAbs]

theorem axisTail_sum (x : Vertex) (i : Fin 3) (d : ℤ) :
    lineSum areaEdge x (axisTail x i d) =
      if i = 1 then (intCoord x 0 : ℝ) * d else 0 := by
  have he : axisTail x i d = (List.range d.natAbs).map
      (fun k => axisPoint x i d.sign (k+1)) := by
    unfold axisTail
    change ((List.range d.natAbs).flatMap (fun k : ℕ => [(k : ℤ)])).map
      (fun k => ofInt fun j => intCoord x j + if j = i then d.sign * (k+1) else 0) = _
    simp only [← List.map_eq_flatMap]
    rw [List.map_map]
    congr 1
  rw [he]
  rw [axisRun_sum]
  split_ifs
  · have hd : (d.sign : ℝ) * (d.natAbs : ℝ) = (d : ℝ) := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.sign_mul_natAbs d)
      simpa only [Int.cast_mul, Int.cast_natCast] using h
    rw [mul_assoc, hd]
  · rfl

end SFLean.Full.Routes.Fix.Reuse.RTW048
