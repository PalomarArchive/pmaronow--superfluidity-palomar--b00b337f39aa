module

public import SFLean.W.RTW079.Walks
public import SFLean.W.RTW079.Budget

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW079

theorem translate_injective (a : Vertex) : Function.Injective (translate a) := by
  intro x y h
  apply vertexEquiv.injective
  funext i
  have hi := congrArg (fun z => intCoord z i) h
  change intCoord a i + intCoord x i = intCoord a i + intCoord y i at hi
  exact add_left_cancel hi

theorem face_translate (a : Vertex) {x y : Vertex} (h : face x y) :
    face (translate a x) (translate a y) := by
  obtain ⟨i, hi, hr⟩ := (face_dictionary x y).1 h
  apply (face_dictionary _ _).2
  refine ⟨i, ?_, ?_⟩
  · change |(intCoord a i+intCoord x i)-(intCoord a i+intCoord y i)| = 1
    change |intCoord x i-intCoord y i| = 1 at hi
    simpa only [add_sub_add_left_eq_sub] using hi
  · intro j hj
    change intCoord a j+intCoord x j = intCoord a j+intCoord y j
    exact congrArg (fun u : ℤ => intCoord a j+u) (hr j hj)

theorem areaSegment_path (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    (areaSegment H x ω b).IsChain face ∧
    (areaSegment H x ω b).head? = some (anchor H x ω b) ∧
    (areaSegment H x ω b).getLast? =
      some (translate (areaRoot H x ω) (areaBase H ω b (H/64))) := by
  obtain ⟨hc, hh, hl⟩ := segment_path (H/64) (areaBase H ω b)
  refine ⟨List.isChain_map_of_isChain (translate (areaRoot H x ω))
    (fun _ _ h => face_translate (areaRoot H x ω) h) hc, ?_, ?_⟩
  · simp only [areaSegment, List.head?_map, hh, Option.map_some, anchor]
  · simp only [areaSegment, List.getLast?_map, hl, Option.map_some]

theorem areaBase_end (H : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    ∃ c : Fin 4, areaBase H ω b (H/64) = areaBase H ω c 0 := by
  fin_cases b
  · refine ⟨1, ?_⟩
    apply vertexEquiv.injective
    funext i
    change intCoord (areaBase H ω 0 (H/64)) i = intCoord (areaBase H ω 1 0) i
    fin_cases i <;> norm_num [areaBase, intCoord, ofInt, perturb, position] <;> omega
  · refine ⟨2, ?_⟩
    apply vertexEquiv.injective
    funext i
    change intCoord (areaBase H ω 1 (H/64)) i = intCoord (areaBase H ω 2 0) i
    fin_cases i <;> norm_num [areaBase, intCoord, ofInt, perturb, position] <;> omega
  · refine ⟨3, ?_⟩
    apply vertexEquiv.injective
    funext i
    change intCoord (areaBase H ω 2 (H/64)) i = intCoord (areaBase H ω 3 0) i
    fin_cases i <;> norm_num [areaBase, intCoord, ofInt, perturb, position] <;> omega
  · refine ⟨0, ?_⟩
    apply vertexEquiv.injective
    funext i
    change intCoord (areaBase H ω 3 (H/64)) i = intCoord (areaBase H ω 0 0) i
    fin_cases i <;> norm_num [areaBase, intCoord, ofInt, perturb, position] <;> omega

theorem areaBase_start_ne_end (H : ℕ) (hn : 1 ≤ H/64) (ω : AreaSeed H) (b : Fin 4) :
    areaBase H ω b 0 ≠ areaBase H ω b (H/64) := by
  intro he
  have hi := congrArg (fun z => intCoord z 0) he
  fin_cases b <;> norm_num [areaBase, intCoord, ofInt] at hi <;> omega

theorem head_mem_dropLast {W : List Vertex} {a b : Vertex}
    (hh : W.head? = some a) (hl : W.getLast? = some b) (hne : a ≠ b) :
    a ∈ W.dropLast := by
  cases W with
  | nil => simp at hh
  | cons v T =>
    have hva : v = a := by simpa using hh
    subst v
    cases T with
    | nil =>
      have hab : a = b := by simpa using hl
      exact (hne hab).elim
    | cons u U => simp

theorem anchor_mem_polygon (H : ℕ) (hn : 1 ≤ H/64) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    anchor H x ω b ∈ polygon H x ω := by
  obtain ⟨_, hh, hl⟩ := areaSegment_path H x ω b
  have hne : anchor H x ω b ≠
      translate (areaRoot H x ω) (areaBase H ω b (H/64)) := by
    intro h
    exact areaBase_start_ne_end H hn ω b (translate_injective (areaRoot H x ω) h)
  exact List.mem_flatMap.2 ⟨b, by simp, head_mem_dropLast hh hl hne⟩

theorem areaSegment_cells (H : ℕ) (hn : 1 ≤ H/64) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    cells (areaSegment H x ω b) ⊆ cells (polygon H x ω) := by
  obtain ⟨_, _, hl⟩ := areaSegment_path H x ω b
  obtain ⟨c, hc⟩ := areaBase_end H ω b
  have he : areaSegment H x ω b = (areaSegment H x ω b).dropLast ++
      [translate (areaRoot H x ω) (areaBase H ω b (H/64))] :=
    (List.dropLast_append_getLast? _ (by simpa [hl])).symm
  intro z hz
  rw [he] at hz
  rcases List.mem_append.1 hz with hz | hz
  · exact List.mem_flatMap.2 ⟨b, by simp, hz⟩
  · have hez : z = translate (areaRoot H x ω) (areaBase H ω b (H/64)) := by simpa using hz
    rw [hez, hc]
    exact anchor_mem_polygon H hn x ω c

theorem anchor_good (H : ℕ) (hn : 1 ≤ H/64) (x : Vertex) (ω : AreaSeed H)
    (B : Set Vertex) (h : anchorsOK H x ω B) (b : Fin 4) : anchor H x ω b ∉ B := by
  intro hb
  let C := component 1 B (anchor H x ω b)
  have hC : C ∈ metComponents B (polygon H x ω) :=
    (met_component_iff B _ C).2 ⟨_, anchor_mem_polygon H hn x ω b, hb, rfl⟩
  exact h C hC b (fun hext => hext.1 (reaches_refl hb))

end SFLean.Full.W.RTW079
