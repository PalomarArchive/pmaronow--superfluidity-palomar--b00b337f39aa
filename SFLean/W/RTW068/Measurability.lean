module

public import SFLean.Full.Routes.ProbabilityNodes
public import OAI.Analysis.HardSphere.Paths.Index

@[expose] public section

/-!
Measurability of the concrete nominal lists and their encounter, soft-contact,
and finite-environment overlap statistics.
-/

noncomputable section

open MeasureTheory
open scoped Classical

namespace SFLean.Full.W.RTW068

open SFLean.Full.Routes

theorem measurable_position (j : Fin 2) (s : ℕ) :
    Measurable (fun ω : Noise => position ω j s) := by
  exact OAI.HardSphere.DyadicSkeleton.measurable_position j s

theorem measurable_flatMap {Ω A B : Type*} [MeasurableSpace Ω]
    [Countable B] [MeasurableSpace (List B)] [MeasurableSingletonClass (List B)]
    (L : List A) (f : A → Ω → List B) (hf : ∀ a, Measurable (f a)) :
    Measurable (fun ω => L.flatMap (fun a => f a ω)) := by
  induction L with
  | nil => exact measurable_const
  | cons a L ih =>
    exact (measurable_of_countable
      (fun p : List B × List B => p.1 ++ p.2)).comp ((hf a).prodMk ih)

theorem measurable_windingBase (K s : ℕ) :
    Measurable (fun ω : WindingSeed K => windingBase K ω s) := by
  have h₀ := (measurable_position 0 (min s (K-s))).comp
    (measurable_snd : Measurable (Prod.snd : WindingSeed K → Noise))
  have h₁ := (measurable_position 1 (min s (K-s))).comp
    (measurable_snd : Measurable (Prod.snd : WindingSeed K → Noise))
  exact (measurable_of_countable
    (fun p : (Fin K × Fin K) × (ℤ × ℤ) =>
      ofInt ![(s : ℤ), (p.1.1.val : ℤ) + p.2.1, (p.1.2.val : ℤ) + p.2.2])).comp
    (measurable_fst.prodMk (h₀.floor.prodMk h₁.floor))

theorem measurable_areaRoot (H : ℕ) (x : Vertex) :
    Measurable (areaRoot H x) := by
  exact (measurable_of_countable
    (fun r : Fin 3 → Fin (H/2 - (H+2)/3 + 1) =>
      ofInt (fun i => intCoord x i + ((H+2)/3 : ℕ) + (r i).val))).comp
    measurable_fst

theorem measurable_perturb (n : ℕ) (j : Fin 2) (s : ℕ) :
    Measurable (fun ω : Noise => perturb n ω j s) := by
  exact ((measurable_position j (min s (n-s))).div_const 8).floor

theorem measurable_areaBase (H : ℕ) (b : Fin 4) (s : ℕ) :
    Measurable (fun ω : AreaSeed H => areaBase H ω b s) := by
  have hnoise : Measurable (fun ω : AreaSeed H => ω.2 b) :=
    (measurable_pi_apply b).comp measurable_snd
  let F (p : ℤ × ℤ) : Vertex :=
    let n : ℤ := (H/64 : ℕ)
    let t : ℤ := s
    ofInt (if b = 0 then ![t, -2*t+p.1, p.2] else
      if b = 1 then ![n+t, -2*n+2*t+p.1, p.2] else
      if b = 2 then ![2*n-t, 2*t+p.1, p.2] else ![n-t, 2*n-2*t+p.1, p.2])
  exact (measurable_of_countable F).comp
    (((measurable_perturb (H/64) 0 s).comp hnoise).prodMk
      ((measurable_perturb (H/64) 1 s).comp hnoise))

theorem measurable_segment {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (b : Ω → ℕ → Vertex) (hb : ∀ s, Measurable (fun ω => b ω s)) :
    @Measurable Ω (List Vertex) inferInstance ⊤ (fun ω => segment n (b ω)) := by
  let : MeasurableSpace (List Vertex) := ⊤
  have hpieces (s : ℕ) :
      Measurable (fun ω => (refine (b ω s) (b ω (s+1))).dropLast) :=
    (measurable_of_countable
      (fun p : Vertex × Vertex => (refine p.1 p.2).dropLast)).comp
      ((hb s).prodMk (hb (s+1)))
  exact (measurable_of_countable
    (fun p : List Vertex × Vertex => p.1 ++ [p.2])).comp
    ((measurable_flatMap (List.range n) _ hpieces).prodMk (hb n))

theorem measurable_winding (K : ℕ) :
    @Measurable (WindingSeed K) (List (Cell K)) inferInstance ⊤ (winding K) := by
  let : MeasurableSpace (List Vertex) := ⊤
  let : MeasurableSpace (List (Cell K)) := ⊤
  exact (measurable_of_countable
    (fun P : List Vertex => P.dropLast.map (project K))).comp
    (measurable_segment K (windingBase K) (measurable_windingBase K))

theorem measurable_areaSegment (H : ℕ) (x : Vertex) (b : Fin 4) :
    @Measurable (AreaSeed H) (List Vertex) inferInstance ⊤
      (fun ω => areaSegment H x ω b) := by
  let : MeasurableSpace (List Vertex) := ⊤
  exact (measurable_of_countable
    (fun p : Vertex × List Vertex => p.2.map (translate p.1))).comp
    ((measurable_areaRoot H x).prodMk
      (measurable_segment (H/64) (fun ω s => areaBase H ω b s)
        (measurable_areaBase H b)))

theorem measurable_polygon (H : ℕ) (x : Vertex) :
    @Measurable (AreaSeed H) (List Vertex) inferInstance ⊤ (polygon H x) := by
  let : MeasurableSpace (List Vertex) := ⊤
  exact measurable_flatMap (List.finRange 4)
    (fun b ω => (areaSegment H x ω b).dropLast)
    (fun b => (measurable_of_countable (fun P : List Vertex => P.dropLast)).comp
      (measurable_areaSegment H x b))

theorem measurable_statistics {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (f : Ω → List (Cell K))
    (hf : @Measurable Ω (List (Cell K)) inferInstance ⊤ f) (R Rc : ℕ) :
    Measurable (fun z : Ω × Ω => (encounter R (f z.1) (f z.2) : ℝ)) ∧
    Measurable (fun z : Ω × Ω => softContact Rc (f z.1) (f z.2)) ∧
    Measurable (fun z : Finset (Cell K) × (Ω × Ω) =>
      overlap Rc z.1 (f z.2.1) (f z.2.2)) := by
  let : MeasurableSpace (List (Cell K)) := ⊤
  have hpair : Measurable (fun z : Ω × Ω => (f z.1, f z.2)) :=
    (hf.comp measurable_fst).prodMk (hf.comp measurable_snd)
  refine ⟨?_, ?_, ?_⟩
  · exact (measurable_of_countable
      (fun p : List (Cell K) × List (Cell K) => (encounter R p.1 p.2 : ℝ))).comp
      hpair
  · exact (measurable_of_countable
      (fun p : List (Cell K) × List (Cell K) => softContact Rc p.1 p.2)).comp
      hpair
  · have hstat : Measurable
        (fun p : Finset (Cell K) × (List (Cell K) × List (Cell K)) =>
          overlap Rc p.1 p.2.1 p.2.2) := measurable_of_countable _
    have hmap : Measurable (fun z : Finset (Cell K) × (Ω × Ω) =>
        (z.1, (f z.2.1, f z.2.2))) :=
      measurable_fst.prodMk (hpair.comp measurable_snd)
    simpa only [Function.comp_def] using hstat.comp hmap

theorem StatisticsMeasurableStatement_holds :
    SFLean.Full.Routes.StatisticsMeasurableStatement := by
  constructor
  · intro K R Rc _
    exact measurable_statistics (winding K) (measurable_winding K) R Rc
  · intro H R Rc _ x
    exact measurable_statistics (polygon H x) (measurable_polygon H x) R Rc

end SFLean.Full.W.RTW068
