module

public import SFLean.W.RTW052.Refinement

@[expose] public section

noncomputable section
open scoped BigOperators Classical
open SFLean.Full.Routes
namespace SFLean.Full.W.RTW052

lemma cast_range_injective (K : ℕ) (hK : 0 < K) (c : ZMod K) :
    Set.InjOn (fun s : ℕ => (s : ZMod K) + c) (Finset.range K) := by
  have : NeZero K := ⟨Nat.ne_of_gt hK⟩
  intro m hm n hn h
  have hmK := Finset.mem_range.mp hm
  have hnK := Finset.mem_range.mp hn
  change (m : ZMod K) + c = (n : ZMod K) + c at h
  have hv := congrArg (fun z : ZMod K => z.val) (add_right_cancel h)
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hmK, Nat.mod_eq_of_lt hnK] using hv

lemma winding_coordinateWeight_le {a : ℝ} (ha : 0 < a) (K : ℕ) (hK : 20 ≤ K)
    (ω : WindingSeed K) (t : ZMod K) :
    coordinateWeight a t (winding K ω) ≤ 17 * lineMass a := by
  let f : ℤ → ℝ := fun q => lineKernel a t (q : ZMod K)
  have hf : ∀ q, 0 ≤ f q := fun q => lineKernel_nonneg _ _ _
  have h0 : (∑ s ∈ Finset.range K, f (intCoord (windingBase K ω s) 0)) ≤ lineMass a := by
    have h := sum_lineKernel_comp_le ha (Finset.range K) _
      (cast_range_injective K (by omega) 0) t
    simpa [f, windingBase, intCoord, ofInt] using h
  have h1 : (∑ s ∈ Finset.range K, f (intCoord (windingBase K ω (s+1)) 0)) ≤ lineMass a := by
    have h := sum_lineKernel_comp_le ha (Finset.range K) _
      (cast_range_injective K (by omega) 1) t
    simpa [f, windingBase, intCoord, ofInt] using h
  have he : f (intCoord (windingBase K ω K) 0) ≤ lineMass a :=
    (lineKernel_le_one ha _ _).trans (one_le_lineMass ha)
  have hseg := segment_weight_le K (windingBase K ω) f hf (lineMass a)
    (by intro s hs; left; simp [windingBase, intCoord, ofInt])
    (fun s _ => winding_refine_length K s ω) h0 h1 he
  calc
    _ = (((windingLift K ω).dropLast).map fun z => f (intCoord z 0)).sum := by
      simp [coordinateWeight, winding, List.map_map, Function.comp_def, f, project, intCoord]
    _ ≤ ((windingLift K ω).map fun z => f (intCoord z 0)).sum :=
      sum_map_dropLast_le _ _ (fun z => hf _)
    _ ≤ _ := hseg

lemma area_first_injective (H : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    Function.Injective (fun s => intCoord (areaBase H ω b s) 0) := by
  intro s r h
  fin_cases b <;> simp [area_base_first] at h <;> omega

lemma area_segment_coordinateWeight_le {a : ℝ} (ha : 0 < a)
    (H : ℕ) (x : Vertex) (ω : AreaSeed H) (t : ℤ) (b : Fin 4) :
    coordinateWeight a t (areaSegment H x ω b) ≤ 17 * lineMass a := by
  let q := intCoord (areaRoot H x ω) 0
  let f : ℤ → ℝ := fun r => lineKernel a (K := 0) t (q+r : ℤ)
  have hf : ∀ r, 0 ≤ f r := fun r => lineKernel_nonneg _ _ _
  have hinj : Function.Injective (fun s => q + intCoord (areaBase H ω b s) 0) := by
    intro s r h
    exact area_first_injective H ω b (add_left_cancel h)
  have h0 : (∑ s ∈ Finset.range (H/64), f (intCoord (areaBase H ω b s) 0)) ≤ lineMass a :=
    sum_lineKernel_comp_le (K := 0) ha _ _ hinj.injOn t
  have h1 : (∑ s ∈ Finset.range (H/64), f (intCoord (areaBase H ω b (s+1)) 0)) ≤ lineMass a :=
    sum_lineKernel_comp_le (K := 0) ha _ _ (hinj.comp (fun _ _ h => Nat.add_right_cancel h)).injOn t
  have he : f (intCoord (areaBase H ω b (H/64)) 0) ≤ lineMass a :=
    (lineKernel_le_one ha _ _).trans (one_le_lineMass ha)
  have hs := segment_weight_le (H/64) (areaBase H ω b) f hf (lineMass a)
    (fun s _ => area_first_step H s ω b) (fun s _ => area_refine_length H s ω b) h0 h1 he
  simpa [coordinateWeight, areaSegment, List.map_map, Function.comp_def, Routes.translate,
    f, q, intCoord, ofInt] using hs

lemma area_coordinateWeight_le {a : ℝ} (ha : 0 < a) (H : ℕ)
    (x : Vertex) (ω : AreaSeed H) (t : ℤ) :
    coordinateWeight a t (polygon H x ω) ≤ 68 * lineMass a := by
  have hb (b : Fin 4) : coordinateWeight a t ((areaSegment H x ω b).dropLast) ≤
      17 * lineMass a :=
    (sum_map_dropLast_le _ _ (fun _ => lineKernel_nonneg _ _ _)).trans
      (area_segment_coordinateWeight_le ha H x ω t b)
  unfold coordinateWeight polygon
  rw [sum_map_flatMap]
  calc
    _ ≤ ((List.finRange 4).map fun _ => (17 : ℝ) * lineMass a).sum :=
      List.sum_le_sum (fun b _ => hb b)
    _ = _ := by simp; ring

end SFLean.Full.W.RTW052
