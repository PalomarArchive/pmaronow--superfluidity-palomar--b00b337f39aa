module

-- Reused proof work from RTW048.
public import SFLean.Full.Routes.Fix.Reuse.RTW048.Refinement

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SFLean.Full.Routes.Fix.Reuse.RTW048
open SFLean.Full.Routes

theorem lastD_independent (P : List Vertex) (x y : Vertex) (hp : P ≠ []) :
    P.getLastD x = P.getLastD y := by
  induction P using List.reverseRecOn with
  | nil => exact (hp rfl).elim
  | append_singleton as a ih => simp

theorem join_data (P Q : List Vertex) (a b c : Vertex)
    (hp : P ≠ [] ∧ P.headD a = a ∧ P.getLastD a = b)
    (hq : Q ≠ [] ∧ Q.headD b = b ∧ Q.getLastD b = c) :
    (P.dropLast ++ Q ≠ [] ∧ (P.dropLast ++ Q).headD a = a ∧
      (P.dropLast ++ Q).getLastD a = c) ∧
    lineSum areaEdge a (P.dropLast ++ Q) =
      lineSum areaEdge a P + lineSum areaEdge b Q := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro he
      have hlen := congrArg List.length he
      have hlenQ := List.length_pos_iff.mpr hq.1
      simp only [List.length_append, List.length_nil] at hlen
      omega
    · have he : P.dropLast ++ [b] = P := by
        simpa only [hp.2.2] using dropLast_lastD P a hp.1
      have hh : (P.dropLast ++ Q).headD a = (P.dropLast ++ [b]).headD a := by
        cases P.dropLast with
        | nil =>
          simpa only [List.nil_append, List.headD_cons] using
            (show Q.headD a = b from by
              cases Q with
              | nil => exact (hq.1 rfl).elim
              | cons x xs => exact hq.2.1)
        | cons x xs => rfl
      rw [hh, he, hp.2.1]
    · rw [lastD_append, lastD_independent Q _ b hq.1, hq.2.2]
  · exact lineSum_glue areaEdge a b P Q hp.1 hp.2.2 hq.1 hq.2.1 (areaEdge_self b)

theorem area_closed_list (P : List Vertex) (a : Vertex)
    (hp : P ≠ []) (hh : P.headD a = a) (hl : P.getLastD a = a) :
    area P.dropLast = lineSum areaEdge a P := by
  have hh' : P.dropLast.headD a = a := by
    cases P with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys => simpa only [List.dropLast_cons_cons, List.headD_cons] using hh
  rw [area_eq_lineSum _ a hh']
  have he : P.dropLast ++ [a] = P := by
    simpa only [hl] using dropLast_lastD P a hp
  rw [he]

theorem area_four (A B C D : List Vertex) (a b c d : Vertex)
    (ha : A ≠ [] ∧ A.headD a = a ∧ A.getLastD a = b)
    (hb : B ≠ [] ∧ B.headD b = b ∧ B.getLastD b = c)
    (hc : C ≠ [] ∧ C.headD c = c ∧ C.getLastD c = d)
    (hd : D ≠ [] ∧ D.headD d = d ∧ D.getLastD d = a) :
    area (A.dropLast ++ B.dropLast ++ C.dropLast ++ D.dropLast) =
      lineSum areaEdge a A + lineSum areaEdge b B +
        lineSum areaEdge c C + lineSum areaEdge d D := by
  obtain ⟨hab, hsab⟩ := join_data A B a b c ha hb
  obtain ⟨habc, hsabc⟩ := join_data (A.dropLast ++ B) C a c d hab hc
  obtain ⟨habcd, hsabcd⟩ := join_data ((A.dropLast ++ B).dropLast ++ C) D a d a habc hd
  have he : (((A.dropLast ++ B).dropLast ++ C).dropLast ++ D).dropLast =
      A.dropLast ++ B.dropLast ++ C.dropLast ++ D.dropLast := by
    simp only [List.dropLast_append_of_ne_nil hb.1,
      List.dropLast_append_of_ne_nil hc.1, List.dropLast_append_of_ne_nil hd.1]
  rw [← he, area_closed_list _ a habcd.1 habcd.2.1 habcd.2.2, hsabcd, hsabc, hsab]

theorem finite_parts (u v : ℕ → ℝ) (n : ℕ) :
    (∑ s ∈ Finset.range n, u (s+1) * (v (s+1) - v s)) =
      u n * v n - u 0 * v 0 -
        ∑ s ∈ Finset.range n, v s * (u (s+1) - u s) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ, ih]; ring

theorem segment_flux (n : ℕ) (b : ℕ → Vertex) :
    lineSum areaEdge (b 0) (Routes.segment n b) =
      (intCoord (b n) 0 : ℝ) * intCoord (b n) 1 -
        (intCoord (b 0) 0 : ℝ) * intCoord (b 0) 1 -
        ∑ s ∈ Finset.range n, (intCoord (b s) 1 : ℝ) *
          ((intCoord (b (s+1)) 0 : ℝ) - (intCoord (b s) 0 : ℝ)) := by
  rw [segment_sum]
  exact finite_parts (fun s => (intCoord (b s) 0 : ℝ))
    (fun s => (intCoord (b s) 1 : ℝ)) n

end SFLean.Full.Routes.Fix.Reuse.RTW048
