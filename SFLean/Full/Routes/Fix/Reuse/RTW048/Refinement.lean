module

-- Reused proof work from RTW048.
public import SFLean.Full.Routes.Fix.Reuse.RTW048.ListCalculus

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SFLean.Full.Routes.Fix.Reuse.RTW048
open SFLean.Full.Routes

theorem vertex_ext {x y : Vertex} (h : ∀ i, intCoord x i = intCoord y i) : x = y := by
  cases x
  cases y
  congr 1
  funext i
  exact h i

theorem lastD_append (P Q : List Vertex) (x : Vertex) :
    (P ++ Q).getLastD x = Q.getLastD (P.getLastD x) := by
  induction P generalizing x with
  | nil => rfl
  | cons a as ih => simpa only [List.cons_append, List.getLastD_cons] using ih a

theorem dropLast_lastD (P : List Vertex) (x : Vertex) (hp : P ≠ []) :
    P.dropLast ++ [P.getLastD x] = P := by
  induction P using List.reverseRecOn with
  | nil => exact (hp rfl).elim
  | append_singleton as a ih => simp

@[simp] theorem refine_nonempty (x y : Vertex) : refine x y ≠ [] := by
  simp [refine]

@[simp] theorem refine_head (x y z : Vertex) : (refine x y).headD z = x := by
  simp [refine]

theorem axis0_last (x y : Vertex) :
    (axisTail x 0 (intCoord y 0 - intCoord x 0)).getLastD x =
      ofInt ![intCoord y 0, intCoord x 1, intCoord x 2] := by
  rw [axisTail_last]
  apply vertex_ext
  intro i
  fin_cases i <;> simp

theorem axis1_last (x y : Vertex) :
    (axisTail (ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]) 1
      (intCoord y 1 - intCoord x 1)).getLastD
      (ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]) =
      ofInt ![intCoord y 0, intCoord y 1, intCoord x 2] := by
  rw [axisTail_last]
  apply vertex_ext
  intro i
  fin_cases i <;> simp

theorem axis2_last (x y : Vertex) :
    (axisTail (ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]) 2
      (intCoord y 2 - intCoord x 2)).getLastD
      (ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]) = y := by
  rw [axisTail_last]
  apply vertex_ext
  intro i
  fin_cases i <;> simp

@[simp] theorem refine_last (x y : Vertex) : (refine x y).getLastD x = y := by
  simp only [refine, lastD_append, List.getLastD_cons, List.getLastD_nil,
    axis0_last, axis1_last, axis2_last]

theorem refine_sum (x y : Vertex) :
    lineSum areaEdge x (refine x y) =
      (intCoord y 0 : ℝ) * ((intCoord y 1 : ℝ) - (intCoord x 1 : ℝ)) := by
  simp only [refine, lineSum_append, lastD_append, List.getLastD_cons,
    List.getLastD_nil, axis0_last, axis1_last, lineSum, areaEdge_self,
    axisTail_sum]
  simp

@[simp] theorem segment_nonempty (n : ℕ) (b : ℕ → Vertex) : Routes.segment n b ≠ [] := by
  simp [Routes.segment]

@[simp] theorem segment_last (n : ℕ) (b : ℕ → Vertex) (x : Vertex) :
    (Routes.segment n b).getLastD x = b n := by
  simp [Routes.segment]

theorem segment_succ (n : ℕ) (b : ℕ → Vertex) :
    Routes.segment (n+1) b = (Routes.segment n b).dropLast ++ refine (b n) (b (n+1)) := by
  unfold Routes.segment
  rw [List.range_succ]
  simp only [List.flatMap_append, List.flatMap_singleton, List.dropLast_concat,
    List.append_assoc]
  congr 1
  have hl := refine_last (b n) (b (n+1))
  have hp := refine_nonempty (b n) (b (n+1))
  have he : (refine (b n) (b (n+1))).dropLast ++ [b (n+1)] =
      refine (b n) (b (n+1)) := by
    simpa only [hl] using dropLast_lastD _ (b n) hp
  exact he

@[simp] theorem segment_head (n : ℕ) (b : ℕ → Vertex) (x : Vertex) :
    (Routes.segment n b).headD x = b 0 := by
  induction n with
  | zero => simp [Routes.segment]
  | succ n ih =>
    rw [segment_succ]
    cases he : (Routes.segment n b).dropLast with
    | nil =>
      have h : Routes.segment n b = [b n] := by
        have hp := segment_nonempty n b
        cases hn : Routes.segment n b with
        | nil => exact (hp hn).elim
        | cons a as =>
          cases as with
          | nil => simpa [hn] using congrArg (fun t => [t]) (segment_last n b x)
          | cons c cs => simp [hn] at he
      have hbn : b n = b 0 := by simpa [h] using ih
      simpa only [List.nil_append, refine_head] using hbn
    | cons a as =>
      have h : (Routes.segment n b).headD x = a := by
        cases hn : Routes.segment n b with
        | nil => simp [hn] at he
        | cons c cs =>
          cases cs with
          | nil => simp [hn] at he
          | cons d ds => simpa [hn] using congrArg (fun p => p.headD x) he
      simpa using h.symm.trans ih

theorem segment_sum (n : ℕ) (b : ℕ → Vertex) :
    lineSum areaEdge (b 0) (Routes.segment n b) =
      ∑ s ∈ Finset.range n, (intCoord (b (s+1)) 0 : ℝ) *
        ((intCoord (b (s+1)) 1 : ℝ) - (intCoord (b s) 1 : ℝ)) := by
  induction n with
  | zero => simp [Routes.segment, lineSum]
  | succ n ih =>
    rw [segment_succ, lineSum_glue areaEdge (b 0) (b n) _ _
      (segment_nonempty n b) (segment_last n b (b 0))
      (refine_nonempty _ _) (refine_head _ _ _) (areaEdge_self _), ih,
      refine_sum, Finset.sum_range_succ]

theorem lineSum_translate (r x : Vertex) (P : List Vertex) :
    lineSum areaEdge (translate r x) (P.map (translate r)) =
      lineSum areaEdge x P + (intCoord r 0 : ℝ) *
        ((intCoord (P.getLastD x) 1 : ℝ) - (intCoord x 1 : ℝ)) := by
  induction P generalizing x with
  | nil => simp [lineSum]
  | cons y ys ih =>
    simp only [List.map_cons, lineSum, List.getLastD_cons]
    rw [ih]
    simp only [areaEdge, translate, intCoord_ofInt, Int.cast_add]
    ring

end SFLean.Full.Routes.Fix.Reuse.RTW048
