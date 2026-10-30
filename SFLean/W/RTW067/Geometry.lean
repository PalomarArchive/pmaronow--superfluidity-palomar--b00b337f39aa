module

public import SFLean.Full.Routes.DonorProofs

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW067
open SFLean.Full.Routes

theorem rootWidth_pos (H : ℕ) : 0 < rootWidth H := by
  unfold rootWidth
  omega

theorem rootWidth_lower (H : ℕ) (hH : 2^14 ≤ H) : H ≤ 7 * rootWidth H := by
  unfold rootWidth
  omega

theorem perturb_step (n : ℕ) (ω : Noise) (j : Fin 2) (s : ℕ) (hs : s < n) :
    (perturb n ω j (s+1) - perturb n ω j s).natAbs ≤ 2 := by
  have hf : Nat.dist (min (s+1) (n-(s+1))) (min s (n-s)) ≤ 1 := by
    unfold Nat.dist
    omega
  have hp := (velocityBounds_proved.2.2 ω j 0).2.2
    (min (s+1) (n-(s+1))) (min s (n-s))
  have hd : (Nat.dist (min (s+1) (n-(s+1))) (min s (n-s)) : ℝ) ≤ 1 := by
    exact_mod_cast hf
  have hb : |position ω j (min (s+1) (n-(s+1))) / 8 -
      position ω j (min s (n-s)) / 8| ≤ 3/2 := by
    rw [← sub_div, abs_div]
    norm_num
    linarith
  have h := OAI.HardSphere.DyadicSkeleton.floor_abs_sub_le_two _ _ hb
  have hc : ((perturb n ω j (s+1) - perturb n ω j s).natAbs : ℤ) ≤ 2 := by
    simpa only [perturb, Int.natCast_natAbs] using h
  exact_mod_cast hc

theorem areaBase_step (H : ℕ) (ω : AreaSeed H) (b : Fin 4) (s : ℕ)
    (hs : s < H/64) :
    (intCoord (areaBase H ω b (s+1)) 0 - intCoord (areaBase H ω b s) 0).natAbs ≤ 1 ∧
    (intCoord (areaBase H ω b (s+1)) 1 - intCoord (areaBase H ω b s) 1).natAbs ≤ 4 ∧
    (intCoord (areaBase H ω b (s+1)) 2 - intCoord (areaBase H ω b s) 2).natAbs ≤ 2 := by
  have h0 := perturb_step (H/64) (ω.2 b) 0 s hs
  have h1 := perturb_step (H/64) (ω.2 b) 1 s hs
  have h0' : |perturb (H/64) (ω.2 b) 0 (s+1) - perturb (H/64) (ω.2 b) 0 s| ≤ (2:ℤ) := by
    have hc : ((perturb (H/64) (ω.2 b) 0 (s+1) - perturb (H/64) (ω.2 b) 0 s).natAbs : ℤ) ≤ 2 := by exact_mod_cast h0
    simpa only [Int.natCast_natAbs] using hc
  have h1' : |perturb (H/64) (ω.2 b) 1 (s+1) - perturb (H/64) (ω.2 b) 1 s| ≤ (2:ℤ) := by
    have hc : ((perturb (H/64) (ω.2 b) 1 (s+1) - perturb (H/64) (ω.2 b) 1 s).natAbs : ℤ) ≤ 2 := by exact_mod_cast h1
    simpa only [Int.natCast_natAbs] using hc
  simp only [abs_le] at h0' h1'
  fin_cases b <;> simp [areaBase, intCoord, ofInt] at * <;> omega

theorem refine_length (x y : Vertex) :
    (refine x y).length = 1 +
      (intCoord y 0-intCoord x 0).natAbs +
      (intCoord y 1-intCoord x 1).natAbs +
      (intCoord y 2-intCoord x 2).natAbs := by
  simp [refine, axisTail]
  omega

theorem areaSegment_length (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    (areaSegment H x ω b).length ≤ 7*(H/64)+1 := by
  simp only [areaSegment, List.length_map, Routes.segment, List.length_append,
    List.length_singleton, List.length_flatMap]
  suffices ((List.range (H/64)).map
      (fun s => ((refine (areaBase H ω b s) (areaBase H ω b (s+1))).dropLast).length)).sum
      ≤ 7*(H/64) by omega
  calc
    _ ≤ ((List.range (H/64)).map (fun _ => 7)).sum := by
      apply List.sum_le_sum
      intro s hs
      have h := areaBase_step H ω b s (List.mem_range.mp hs)
      simp only [List.length_dropLast, refine_length]
      omega
    _ = _ := by simp [List.sum_replicate, Nat.mul_comm]

theorem polygon_length (H : ℕ) (x : Vertex) (ω : AreaSeed H) :
    (polygon H x ω).length ≤ 28*(H/64) := by
  simp only [polygon, List.length_flatMap]
  calc
    _ ≤ ((List.finRange 4).map (fun _ => 7*(H/64))).sum := by
      apply List.sum_le_sum
      intro b _
      have h := areaSegment_length H x ω b
      simp only [List.length_dropLast]
      omega
    _ = _ := by simp [List.sum_replicate, Nat.mul_comm]; omega

theorem measurable_perturb (n : ℕ) (j : Fin 2) (s : ℕ) :
    Measurable (fun ω : Noise => perturb n ω j s) := by
  exact Int.measurable_floor.comp
    ((OAI.HardSphere.DyadicSkeleton.measurable_position j _).div_const 8)

theorem measurable_areaBase (H : ℕ) (b : Fin 4) (s : ℕ) :
    Measurable (fun ω : AreaSeed H => areaBase H ω b s) := by
  have hnoise : Measurable (fun ω : AreaSeed H => ω.2 b) :=
    (measurable_pi_apply b).comp measurable_snd
  have h0 := (measurable_perturb (H/64) 0 s).comp hnoise
  have h1 := (measurable_perturb (H/64) 1 s).comp hnoise
  have hm : Measurable (fun ω : AreaSeed H =>
      (perturb (H/64) (ω.2 b) 0 s, perturb (H/64) (ω.2 b) 1 s)) := h0.prodMk h1
  exact (measurable_of_countable (fun de : ℤ × ℤ =>
    ofInt (if b = 0 then ![(s:ℤ), -2*s+de.1, de.2] else
      if b = 1 then ![(H/64:ℕ)+(s:ℤ), -2*(H/64:ℕ)+2*s+de.1, de.2] else
      if b = 2 then ![2*(H/64:ℕ)-(s:ℤ), 2*s+de.1, de.2] else
        ![(H/64:ℕ)-(s:ℤ), 2*(H/64:ℕ)-2*s+de.1, de.2]))).comp hm

theorem measurable_areaRoot (H : ℕ) (x : Vertex) : Measurable (areaRoot H x) := by
  exact (measurable_of_countable (fun r : Fin 3 → Fin (rootWidth H) =>
    ofInt fun i => intCoord x i + ((H+2)/3:ℕ) + (r i).val)).comp measurable_fst

theorem measurable_polygon (H : ℕ) (x : Vertex) :
    letI : MeasurableSpace (List Vertex) := ⊤
    Measurable (polygon H x) := by
  letI : MeasurableSpace (List Vertex) := ⊤
  have hseg (b : Fin 4) : Measurable (fun ω : AreaSeed H => areaSegment H x ω b) := by
    have hb : Measurable (fun ω : AreaSeed H => fun s : Fin (H/64+1) => areaBase H ω b s) :=
      measurable_pi_iff.mpr (fun s => measurable_areaBase H b s)
    let f := fun p : Vertex × (Fin (H/64+1) → Vertex) =>
      ((List.range (H/64)).flatMap (fun s =>
        (refine (p.2 ⟨s % (H/64+1), Nat.mod_lt _ (by omega)⟩)
          (p.2 ⟨(s+1) % (H/64+1), Nat.mod_lt _ (by omega)⟩)).dropLast) ++
        [p.2 ⟨H/64, by omega⟩]).map (translate p.1)
    have hm := (measurable_of_countable f).comp ((measurable_areaRoot H x).prodMk hb)
    convert hm using 1
    funext ω
    dsimp [f, areaSegment, Routes.segment]
    congr 2
    apply List.flatMap_congr
    intro s hs
    simp only [List.mem_range] at hs
    simp [Nat.mod_eq_of_lt (show s < H/64+1 by omega),
      Nat.mod_eq_of_lt (show s+1 < H/64+1 by omega)]
  have hm : Measurable (fun ω : AreaSeed H => fun b : Fin 4 => areaSegment H x ω b) :=
    measurable_pi_iff.mpr hseg
  exact (measurable_of_countable (fun f : Fin 4 → List Vertex =>
    (List.finRange 4).flatMap fun b => (f b).dropLast)).comp hm

end SFLean.Full.W.RTW067
