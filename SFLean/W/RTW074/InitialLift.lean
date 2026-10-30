module

public import SFLean.W.RTW074.Refinement

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW074
open SFLean.Full.Routes

theorem dropLast_append_last {A : Type*} {W : List A} {b : A}
    (hb : W.getLast? = some b) : W.dropLast ++ [b] = W := by
  obtain ⟨V, rfl⟩ := List.getLast?_eq_some_iff.mp hb
  simp only [List.dropLast_concat]

theorem segment_succ (n : ℕ) (b : ℕ → Vertex) :
    segment (n + 1) b = (segment n b).dropLast ++ refine (b n) (b (n + 1)) := by
  have hlast := dropLast_append_last (refine_spec (b n) (b (n + 1))).2.2
  simp only [SFLean.Full.Routes.segment, List.range_succ, List.flatMap_append, List.flatMap_singleton,
    List.dropLast_concat, List.append_assoc, hlast]

theorem segment_spec (n : ℕ) (b : ℕ → Vertex) :
    openWalk (segment n b) ∧ (segment n b).head? = some (b 0) ∧
      (segment n b).getLast? = some (b n) := by
  induction n with
  | zero => simp [SFLean.Full.Routes.segment, openWalk]
  | succ n ih =>
    rw [segment_succ]
    have hr := refine_spec (b n) (b (n + 1))
    exact join_walks ih.1 hr.1 ih.2.1 ih.2.2 hr.2.1 hr.2.2

theorem windingBase_project_end (K : ℕ) (ω : WindingSeed K) :
    project K (windingBase K ω K) = project K (windingBase K ω 0) := by
  unfold project
  apply congrArg (Cell.mk (K := K))
  funext i
  fin_cases i <;> simp [project, windingBase, intCoord, ofInt, position]

theorem windingBase_end_ne {K : ℕ} (hK : 0 < K) (ω : WindingSeed K) :
    windingBase K ω 0 ≠ windingBase K ω K := by
  intro he
  have hh := congrArg (fun z => intCoord z 0) he
  simp only [windingBase, intCoord, ofInt, Matrix.cons_val_zero, Nat.cast_zero] at hh
  omega

theorem windingLift_original_support {K : ℕ} (hK : 0 < K) (ω : WindingSeed K) :
    ∀ z ∈ windingLift K ω, project K z ∈ winding K ω := by
  have hspec := segment_spec K (windingBase K ω)
  change openWalk (windingLift K ω) ∧
    (windingLift K ω).head? = some (windingBase K ω 0) ∧
    (windingLift K ω).getLast? = some (windingBase K ω K) at hspec
  have haW : windingBase K ω 0 ∈ windingLift K ω := List.mem_of_head? hspec.2.1
  have haDrop : windingBase K ω 0 ∈ (windingLift K ω).dropLast := by
    apply List.mem_dropLast_of_mem_of_ne_getLast? haW
    simpa only [hspec.2.2, ne_eq, Option.some.injEq] using windingBase_end_ne hK ω
  have hsplit := dropLast_append_last hspec.2.2
  intro z hz
  rw [← hsplit, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz | rfl
  · exact List.mem_map.mpr ⟨z, hz, rfl⟩
  · exact List.mem_map.mpr ⟨windingBase K ω 0, haDrop, (windingBase_project_end K ω).symm⟩

end SFLean.Full.W.RTW074
