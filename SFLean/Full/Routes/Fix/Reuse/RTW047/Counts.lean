module

-- Reused proof work from RTW047.
public import SFLean.Full.Routes.Fix.Reuse.RTW047.Steps

@[expose] public section

noncomputable section
open SFLean.Full.Routes
open scoped Classical
namespace SFLean.Full.Routes.Fix.Reuse.RTW047

def levelCount (P : List Vertex) (t : ℤ) : ℕ :=
  P.countP fun z => decide (intCoord z 0 = t)

theorem levelCount_eq (P : List Vertex) (t : ℤ) :
    levelCount P t = (P.filter fun z => intCoord z 0 = t).length :=
  List.countP_eq_length_filter

theorem levelCount_append (P Q : List Vertex) (t : ℤ) :
    levelCount (P ++ Q) t = levelCount P t + levelCount Q t := by
  simp [levelCount]

theorem levelCount_cons (x : Vertex) (P : List Vertex) (t : ℤ) :
    levelCount (x :: P) t = (if intCoord x 0 = t then 1 else 0) + levelCount P t := by
  simp [levelCount, List.countP_cons, Nat.add_comm]

theorem refine_count (x y : Vertex) (t : ℤ)
    (h : (intCoord y 0-intCoord x 0).natAbs = 1)
    (h1 : |intCoord y 1-intCoord x 1| ≤ 3)
    (h2 : |intCoord y 2-intCoord x 2| ≤ 1) :
    levelCount (refine x y).dropLast t ≤
      (if intCoord x 0 = t then 1 else 0) + 4*(if intCoord y 0 = t then 1 else 0) := by
  have hf : (refine x y).dropLast = x :: (refine x y).tail.dropLast := by
    rw [refine_form x y h]
    simp
  rw [hf, levelCount_cons]
  apply Nat.add_le_add_left
  by_cases hy : intCoord y 0 = t
  · simp only [hy, ite_true, Nat.mul_one]
    have hc : levelCount (refine x y).tail.dropLast t ≤
        (refine x y).tail.dropLast.length := List.countP_le_length
    have hl := refine_tail_length x y h h1 h2
    simp only [List.length_dropLast] at hc
    omega
  · simp only [hy, ite_false, Nat.mul_zero]
    apply Nat.le_zero.mpr
    apply List.countP_eq_zero.mpr
    intro z hz
    have he := refine_tail_level x y h z (List.mem_of_mem_dropLast hz)
    simp [he, hy]

theorem flatMap_refine_count (L : List ℕ) (b : ℕ → Vertex) (t : ℤ)
    (h : ∀ s ∈ L,
      (intCoord (b (s+1)) 0-intCoord (b s) 0).natAbs = 1 ∧
      |intCoord (b (s+1)) 1-intCoord (b s) 1| ≤ 3 ∧
      |intCoord (b (s+1)) 2-intCoord (b s) 2| ≤ 1) :
    levelCount (L.flatMap fun s => (refine (b s) (b (s+1))).dropLast) t ≤
      L.countP (fun s => decide (intCoord (b s) 0 = t)) +
      4*L.countP (fun s => decide (intCoord (b (s+1)) 0 = t)) := by
  induction L with
  | nil => simp [levelCount]
  | cons s L ih =>
    have hh := h s (by simp)
    have hi := ih (fun r hr => h r (by simp [hr]))
    have hc := refine_count (b s) (b (s+1)) t hh.1 hh.2.1 hh.2.2
    simp only [List.flatMap_cons, levelCount_append]
    simp only [List.countP_cons, decide_eq_true_eq]
    split_ifs at * <;> omega

def baseCount (H : ℕ) (ω : AreaSeed H) (b : Fin 4) (e : ℕ) (t : ℤ) : ℕ :=
  (List.range (H/64)).countP fun s => decide (intCoord (areaBase H ω b (s+e)) 0 = t)

theorem segment_count (H : ℕ) (ω : AreaSeed H) (b : Fin 4) (t : ℤ) :
    levelCount (segment (H/64) (areaBase H ω b)).dropLast t ≤
      baseCount H ω b 0 t + 4*baseCount H ω b 1 t := by
  simpa [SFLean.Full.Routes.segment, baseCount] using
    flatMap_refine_count (List.range (H/64)) (areaBase H ω b) t
      (fun s hs => areaBase_steps H ω b s (List.mem_range.mp hs))

theorem areaBase_level_injective (H : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    Function.Injective (fun s => intCoord (areaBase H ω b s) 0) := by
  intro s t h
  fin_cases b <;> norm_num [areaBase, intCoord, ofInt] at h <;> omega

theorem baseCount_le_one (H : ℕ) (ω : AreaSeed H) (b : Fin 4) (e : ℕ) (t : ℤ) :
    baseCount H ω b e t ≤ 1 := by
  have hf : Function.Injective (fun s => intCoord (areaBase H ω b (s+e)) 0) := by
    intro s r he
    have hh := areaBase_level_injective H ω b he
    omega
  have hn := (List.nodup_range (n := H/64)).map hf
  have hc := List.nodup_iff_count_le_one.mp hn t
  simpa only [baseCount, List.count, List.countP_map, Function.comp_def,
    Bool.beq_eq_decide_eq] using hc

theorem baseCount_pos (H : ℕ) (ω : AreaSeed H) (b : Fin 4) (e : ℕ) (t : ℤ)
    (h : 0 < baseCount H ω b e t) :
    ∃ s < H/64, intCoord (areaBase H ω b (s+e)) 0 = t := by
  obtain ⟨s, hs, he⟩ := List.countP_pos_iff.mp h
  exact ⟨s, List.mem_range.mp hs, of_decide_eq_true he⟩

theorem lower_baseCount (H : ℕ) (ω : AreaSeed H) (e : ℕ) (t : ℤ) :
    baseCount H ω 0 e t + baseCount H ω 1 e t ≤ 1 := by
  have h0 := baseCount_le_one H ω 0 e t
  have h1 := baseCount_le_one H ω 1 e t
  by_cases hz0 : baseCount H ω 0 e t = 0
  · omega
  by_cases hz1 : baseCount H ω 1 e t = 0
  · omega
  obtain ⟨s, hs, he⟩ := baseCount_pos H ω 0 e t (by omega)
  obtain ⟨r, hr, hf⟩ := baseCount_pos H ω 1 e t (by omega)
  norm_num [areaBase, intCoord, ofInt] at he hf
  omega

theorem upper_baseCount (H : ℕ) (ω : AreaSeed H) (e : ℕ) (t : ℤ) :
    baseCount H ω 2 e t + baseCount H ω 3 e t ≤ 1 := by
  have h2 := baseCount_le_one H ω 2 e t
  have h3 := baseCount_le_one H ω 3 e t
  by_cases hz2 : baseCount H ω 2 e t = 0
  · omega
  by_cases hz3 : baseCount H ω 3 e t = 0
  · omega
  obtain ⟨s, hs, he⟩ := baseCount_pos H ω 2 e t (by omega)
  obtain ⟨r, hr, hf⟩ := baseCount_pos H ω 3 e t (by omega)
  norm_num [areaBase, intCoord, ofInt] at he hf
  omega

theorem levelCount_translate (P : List Vertex) (x : Vertex) (t : ℤ) :
    levelCount (P.map (translate x)) t = levelCount P (t-intCoord x 0) := by
  unfold levelCount
  rw [List.countP_map]
  apply List.countP_congr
  intro z hz
  simp only [Function.comp_apply, decide_eq_true_eq]
  change intCoord x 0 + intCoord z 0 = t ↔ intCoord z 0 = t-intCoord x 0
  omega

theorem polygon_count (H : ℕ) (x : Vertex) (ω : AreaSeed H) (t : ℤ) :
    levelCount (polygon H x ω) t ≤ 10 := by
  let u := t-intCoord (areaRoot H x ω) 0
  have h0 := segment_count H ω 0 u
  have h1 := segment_count H ω 1 u
  have h2 := segment_count H ω 2 u
  have h3 := segment_count H ω 3 u
  have hs0 := lower_baseCount H ω 0 u
  have hs1 := upper_baseCount H ω 0 u
  have he0 := lower_baseCount H ω 1 u
  have he1 := upper_baseCount H ω 1 u
  have hr : List.finRange 4 = [0,1,2,3] := by decide
  simp only [polygon, hr, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    levelCount_append, areaSegment, ← List.map_dropLast, levelCount_translate]
  change levelCount (segment (H/64) (areaBase H ω 0)).dropLast u +
    (levelCount (segment (H/64) (areaBase H ω 1)).dropLast u +
    (levelCount (segment (H/64) (areaBase H ω 2)).dropLast u +
    levelCount (segment (H/64) (areaBase H ω 3)).dropLast u)) ≤ 10
  omega

theorem AreaLevelsStatement_holds : SFLean.Full.Routes.AreaLevelsStatement := by
  intro H hH x ω
  constructor
  · intro t
    rw [← levelCount_eq]
    exact polygon_count H x ω t
  · intro b s hs z hz
    exact area_refine_distance H ω b s hs z hz

end SFLean.Full.Routes.Fix.Reuse.RTW047
