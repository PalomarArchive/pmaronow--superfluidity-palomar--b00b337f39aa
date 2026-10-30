module

-- Reused proof work from RTW104.
public import SFLean.Full.Routes.Fix.Reuse.RTW104.AreaAlgebra

@[expose] public section

noncomputable section
open scoped BigOperators Classical
open SFLean.Full.Routes

namespace SFLean.Full.Routes.Fix.Reuse.RTW104

theorem vertex_ext {x y : Vertex} (h : ∀ i, intCoord x i = intCoord y i) : x = y := by
  cases x
  cases y
  congr
  funext i
  exact h i

theorem axisTail_end (x : Vertex) (i : Fin 3) (d : ℤ) (hd : d ≠ 0) :
    (axisTail x i d).getLast? =
      some (ofInt fun j => intCoord x j + if j = i then d else 0) := by
  have hn : d.natAbs ≠ 0 := by simpa using hd
  unfold axisTail
  simp only [LawfulMonad.bind_pure_comp]
  change (((List.range d.natAbs).map (fun k : ℕ => (k : ℤ))).map
    (fun k : ℤ => ofInt fun j => intCoord x j + if j = i then d.sign * (k + 1) else 0)).getLast? = _
  rw [List.getLast?_map, List.getLast?_map, List.getLast?_range, ite_eq_right hn]
  simp only [Option.map_some]
  congr 1
  apply vertex_ext
  intro j
  change intCoord x j + (if j = i then d.sign * (((d.natAbs - 1 : ℕ) : ℤ) + 1) else 0) =
    intCoord x j + (if j = i then d else 0)
  by_cases hj : j = i
  · simp only [hj, ite_true]
    have he : ((d.natAbs - 1 : ℕ) : ℤ) + 1 = (d.natAbs : ℤ) := by omega
    rw [he, Int.sign_mul_natAbs]
  · simp [hj]

theorem axisTail_append_end (W : List Vertex) (x y : Vertex) (i : Fin 3)
    (hxy : ∀ j, j ≠ i → intCoord x j = intCoord y j)
    (hw : W.getLast? = some x) :
    (W ++ axisTail x i (intCoord y i - intCoord x i)).getLast? = some y := by
  by_cases hd : intCoord y i - intCoord x i = 0
  · have he : x = y := by
      apply vertex_ext
      intro j
      by_cases hj : j = i
      · subst j; omega
      · exact hxy j hj
    simpa [hd, axisTail, he] using hw
  · have he : (ofInt fun j => intCoord x j +
        if j = i then intCoord y i - intCoord x i else 0) = y := by
      apply vertex_ext
      intro j
      change intCoord x j + (if j = i then intCoord y i - intCoord x i else 0) = intCoord y j
      by_cases hj : j = i
      · subst j; simp only [ite_true]; omega
      · simp only [ite_eq_right hj, add_zero, hxy j hj]
    simp only [List.getLast?_append, axisTail_end x i _ hd, he, Option.some_or]

theorem refine_head (x y : Vertex) : (refine x y).head? = some x := by
  simp [refine]

theorem refine_end (x y : Vertex) : (refine x y).getLast? = some y := by
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  have h₀ : ∀ j : Fin 3, j ≠ 0 → intCoord x j = intCoord a j := by
    intro j hj; fin_cases j
    · exact False.elim (hj rfl)
    · rfl
    · rfl
  have h₁ : ∀ j : Fin 3, j ≠ 1 → intCoord a j = intCoord b j := by
    intro j hj; fin_cases j
    · rfl
    · exact False.elim (hj rfl)
    · rfl
  have h₂ : ∀ j : Fin 3, j ≠ 2 → intCoord b j = intCoord y j := by
    intro j hj; fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj rfl)
  have he₀ := axisTail_append_end [x] x a 0 h₀ rfl
  have he₁ := axisTail_append_end _ a b 1 h₁ he₀
  have he₂ := axisTail_append_end _ b y 2 h₂ he₁
  exact he₂

theorem segment_succ (n : ℕ) (b : ℕ → Vertex) :
    segment (n + 1) b = (segment n b).dropLast ++ refine (b n) (b (n + 1)) := by
  have he : (refine (b n) (b (n + 1))).dropLast ++ [b (n + 1)] =
      refine (b n) (b (n + 1)) :=
    List.dropLast_append_getLast? _ (by rw [refine_end]; rfl)
  simp only [SFLean.Full.Routes.segment, List.range_succ, List.flatMap_append, List.flatMap_singleton,
    List.dropLast_concat, List.append_assoc, he]

theorem segment_endpoints (n : ℕ) (b : ℕ → Vertex) :
    (segment n b).head? = some (b 0) ∧ (segment n b).getLast? = some (b n) := by
  induction n with
  | zero => simp [SFLean.Full.Routes.segment]
  | succ n ih =>
    rw [segment_succ]
    exact ⟨head_dropLast_append _ _ _ _ ih.1 ih.2 (refine_head _ _),
      by simp only [List.getLast?_append, refine_end, Option.some_or]⟩

theorem perturb_zero (n : ℕ) (ω : Noise) (j : Fin 2) : perturb n ω j 0 = 0 := by
  simp [perturb, position]

theorem perturb_end (n : ℕ) (ω : Noise) (j : Fin 2) : perturb n ω j n = 0 := by
  simp [perturb, position]

theorem areaBase_next (H : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    areaBase H ω b (H / 64) = areaBase H ω (b + 1) 0 := by
  fin_cases b <;> apply vertex_ext <;> intro i <;> fin_cases i <;>
    norm_num [areaBase, perturb_zero, perturb_end, intCoord, ofInt] <;> ring

theorem areaSegment_endpoints (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    (areaSegment H x ω b).head? = some (anchor H x ω b) ∧
    (areaSegment H x ω b).getLast? = some (anchor H x ω (b + 1)) := by
  have he := segment_endpoints (H / 64) (areaBase H ω b)
  constructor
  · simp only [areaSegment, List.head?_map, he.1, Option.map_some, anchor]
  · simp only [areaSegment, List.getLast?_map, he.2, Option.map_some, areaBase_next, anchor]

theorem anchor_ne_next (H : ℕ) (hH : 64 ≤ H) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    anchor H x ω b ≠ anchor H x ω (b + 1) := by
  intro he
  have h := congrArg (fun z : Vertex => intCoord z 0) he
  have hn : 1 ≤ H / 64 := by omega
  fin_cases b <;>
    norm_num [anchor, translate, areaBase, intCoord, ofInt] at h <;> omega

theorem areaSegment_length_two (H : ℕ) (hH : 64 ≤ H) (x : Vertex)
    (ω : AreaSeed H) (b : Fin 4) : 1 < (areaSegment H x ω b).length := by
  have hh := (areaSegment_endpoints H x ω b).1
  have ht := (areaSegment_endpoints H x ω b).2
  have hn := anchor_ne_next H hH x ω b
  cases he : areaSegment H x ω b with
  | nil => simp [he] at hh
  | cons a W =>
    cases W with
    | nil =>
      simp only [he, List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh ht
      exact False.elim (hn (hh.symm.trans ht))
    | cons c W => simp

theorem anchor_mem_polygon (H : ℕ) (hH : 64 ≤ H) (x : Vertex)
    (ω : AreaSeed H) (b : Fin 4) : anchor H x ω b ∈ polygon H x ω := by
  have hh : (areaSegment H x ω b).dropLast.head? = some (anchor H x ω b) := by
    rw [List.head?_dropLast, ite_eq_left (areaSegment_length_two H hH x ω b),
      (areaSegment_endpoints H x ω b).1]
  apply List.mem_flatMap.mpr
  exact ⟨b, List.mem_finRange _, List.mem_of_head? hh⟩

theorem areaSegment_cells_subset (H : ℕ) (hH : 64 ≤ H) (x : Vertex)
    (ω : AreaSeed H) (b : Fin 4) :
    cells (areaSegment H x ω b) ⊆ cells (polygon H x ω) := by
  intro y hy
  have he : (areaSegment H x ω b).dropLast ++ [anchor H x ω (b + 1)] =
      areaSegment H x ω b := List.dropLast_append_getLast? _
    (by rw [(areaSegment_endpoints H x ω b).2]; rfl)
  change y ∈ areaSegment H x ω b at hy
  rw [← he] at hy
  rcases List.mem_append.mp hy with hy | hy
  · exact List.mem_flatMap.mpr ⟨b, List.mem_finRange _, hy⟩
  · have hy' : y = anchor H x ω (b + 1) := List.mem_singleton.mp hy
    rw [hy']
    exact anchor_mem_polygon H hH x ω (b + 1)

end SFLean.Full.Routes.Fix.Reuse.RTW104
