module

public import SFLean.W.RTW084.FieldGeometry
public import OAI.Analysis.HardSphere.Paths.Index
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section
open MeasureTheory
open scoped Classical

namespace SFLean.Full.W.RTW084
open SFLean.Full.Routes

theorem measurable_list_flatMap {Ω A D : Type*} [MeasurableSpace Ω] [Countable D]
    [MeasurableSpace (List D)] [MeasurableSingletonClass (List D)]
    (f : Ω → A → List D) (hf : ∀ a, Measurable fun ω => f ω a) (L : List A) :
    Measurable fun ω => L.flatMap (f ω) := by
  induction L with
  | nil => exact measurable_const
  | cons a L ih =>
    exact (measurable_of_countable (fun z : List D × List D => z.1 ++ z.2)).comp
      ((hf a).prodMk ih)

theorem measurable_windingBase (K s : ℕ) :
    Measurable fun ω : WindingSeed K => windingBase K ω s := by
  have hp (j : Fin 2) : Measurable fun ω : WindingSeed K =>
      ⌊position ω.2 j (min s (K-s))⌋ :=
    ((show Measurable (fun ω : Noise => position ω j (min s (K-s))) from
      OAI.HardSphere.DyadicSkeleton.measurable_position j (min s (K-s))).comp
        measurable_snd).floor
  exact (measurable_of_countable (fun z : (Fin K × Fin K) × (ℤ × ℤ) =>
    ofInt ![(s : ℤ), (z.1.1.val : ℤ) + z.2.1, (z.1.2.val : ℤ) + z.2.2])).comp
      (measurable_fst.prodMk ((hp 0).prodMk (hp 1)))

theorem measurable_areaRoot (H : ℕ) (x : Vertex) :
    Measurable (areaRoot H x) :=
  (measurable_of_countable (fun r : Fin 3 → Fin (H/2 - (H+2)/3 + 1) =>
    ofInt fun i => intCoord x i + ((H+2)/3 : ℕ) + (r i).val)).comp measurable_fst

theorem measurable_areaBase (H : ℕ) (b : Fin 4) (s : ℕ) :
    Measurable fun ω : AreaSeed H => areaBase H ω b s := by
  have hp (j : Fin 2) : Measurable fun ω : AreaSeed H => perturb (H/64) (ω.2 b) j s :=
    (((show Measurable (fun ω : Noise => position ω j (min s (H/64-s))) from
      OAI.HardSphere.DyadicSkeleton.measurable_position j (min s (H/64-s))).comp
        ((measurable_pi_apply b).comp measurable_snd)).div_const 8).floor
  let n : ℤ := (H/64 : ℕ)
  let t : ℤ := s
  exact (measurable_of_countable (fun z : ℤ × ℤ =>
    ofInt (if b = 0 then ![t, -2*t+z.1, z.2] else
      if b = 1 then ![n+t, -2*n+2*t+z.1, z.2] else
      if b = 2 then ![2*n-t, 2*t+z.1, z.2] else ![n-t, 2*n-2*t+z.1, z.2]))).comp
        ((hp 0).prodMk (hp 1))

section
variable [MeasurableSpace (List Vertex)] [MeasurableSingletonClass (List Vertex)]

theorem measurable_segment {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (b : Ω → ℕ → Vertex) (hb : ∀ s, Measurable fun ω => b ω s) :
    Measurable fun ω => segment n (b ω) := by
  have hr (s : ℕ) : Measurable fun ω => (refine (b ω s) (b ω (s+1))).dropLast :=
    (measurable_of_countable (fun z : Vertex × Vertex => (refine z.1 z.2).dropLast)).comp
      ((hb s).prodMk (hb (s+1)))
  exact (measurable_of_countable (fun z : List Vertex × Vertex => z.1 ++ [z.2])).comp
    ((measurable_list_flatMap _ hr (List.range n)).prodMk (hb n))

theorem measurable_windingLift (K : ℕ) : Measurable (windingLift K) :=
  measurable_segment K (windingBase K) (measurable_windingBase K)

theorem measurable_winding (K : ℕ) [MeasurableSpace (List (Cell K))] :
    Measurable (winding K) :=
  (measurable_of_countable (fun W : List Vertex => W.dropLast.map (project K))).comp
    (measurable_windingLift K)

theorem measurable_areaSegment (H : ℕ) (x : Vertex) (b : Fin 4) :
    Measurable fun ω : AreaSeed H => areaSegment H x ω b :=
  (measurable_of_countable (fun z : Vertex × List Vertex => z.2.map (translate z.1))).comp
    ((measurable_areaRoot H x).prodMk
      (measurable_segment (H/64) (fun ω => areaBase H ω b) (measurable_areaBase H b)))

theorem measurable_polygon (H : ℕ) (x : Vertex) : Measurable (polygon H x) :=
  measurable_list_flatMap _ (fun b =>
    (measurable_of_countable (List.dropLast : List Vertex → List Vertex)).comp
      (measurable_areaSegment H x b)) (List.finRange 4)

end

theorem measurable_anchor (H : ℕ) (x : Vertex) (b : Fin 4) :
    Measurable fun ω : AreaSeed H => anchor H x ω b :=
  (measurable_of_countable (fun z : Vertex × Vertex => translate z.1 z.2)).comp
    ((measurable_areaRoot H x).prodMk (measurable_areaBase H b 0))

end SFLean.Full.W.RTW084
