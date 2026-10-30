module

public import SFLean.W.RTW084.FieldDetours
public import SFLean.W.RTW084.Seeds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped Classical

namespace SFLean.Full.W.RTW084
open SFLean.Full.Routes

def windingRouterData (K : ℕ) (B : Set (Cell K)) (d : List Vertex × Vertex) :
    Option (List (Cell K)) :=
  if windingSizeOK K B (d.1.dropLast.map (project K)) ∧
      windingFillOK K B (d.1.dropLast.map (project K)) d.2 then
    selectWinding K ((detour (project K ⁻¹' B) d.1).dropLast.map (project K))
  else none

def areaRouterData (n : ℕ) (B : Set Vertex)
    (d : (Fin 4 → List Vertex) × (Fin 4 → Vertex)) : Option (List Vertex) :=
  let P := (List.finRange 4).flatMap fun b => (d.1 b).dropLast
  if budgetOK n B P ∧ (∀ C ∈ metComponents B P, ∀ b, d.2 b ∉ fill C) then
    selectArea ((List.finRange 4).flatMap fun b => (detour B (d.1 b)).dropLast)
  else none

section
variable [MeasurableSpace (List Vertex)] [MeasurableSingletonClass (List Vertex)]

theorem measurable_windingRouterData (K : ℕ)
    [MeasurableSpace (Option (List (Cell K)))] :
    Measurable fun z : Set (Cell K) × (List Vertex × Vertex) =>
      windingRouterData K z.1 z.2 := by
  classical
  apply measurable_from_prod_countable_left
  intro d
  let P := d.1.dropLast.map (project K)
  have hd : Measurable fun B : Set (Cell K) => detour (project K ⁻¹' B) d.1 :=
    measurable_detour.comp ((measurable_preimage (project K)).prodMk measurable_const)
  have hr : Measurable fun B : Set (Cell K) =>
      selectWinding K ((detour (project K ⁻¹' B) d.1).dropLast.map (project K)) :=
    (measurable_of_countable (fun W : List Vertex =>
      selectWinding K (W.dropLast.map (project K)))).comp hd
  have ht := (measurable_windingSizeOK K P).and (measurable_windingFillOK K P d.2)
  have hm : Measurable fun B : Set (Cell K) =>
      if windingSizeOK K B P ∧ windingFillOK K B P d.2 then
        selectWinding K ((detour (project K ⁻¹' B) d.1).dropLast.map (project K))
      else none := Measurable.ite ht.setOf hr measurable_const
  convert hm using 1
  funext B
  dsimp only [windingRouterData, P]

theorem measurable_areaRouterData (n : ℕ) [MeasurableSpace (Option (List Vertex))] :
    Measurable fun z : Set Vertex × ((Fin 4 → List Vertex) × (Fin 4 → Vertex)) =>
      areaRouterData n z.1 z.2 := by
  classical
  apply measurable_from_prod_countable_left
  intro d
  let P := (List.finRange 4).flatMap fun b => (d.1 b).dropLast
  have hd (b : Fin 4) : Measurable fun B : Set Vertex => (detour B (d.1 b)).dropLast :=
    (measurable_of_countable (List.dropLast : List Vertex → List Vertex)).comp
      (measurable_detour.comp (measurable_id.prodMk measurable_const))
  have hr : Measurable fun B : Set Vertex =>
      selectArea ((List.finRange 4).flatMap fun b => (detour B (d.1 b)).dropLast) :=
    (measurable_of_countable selectArea).comp
      (measurable_list_flatMap _ hd (List.finRange 4))
  have ht := (measurable_budgetOK n P).and (measurable_anchors_test P d.2)
  have hm : Measurable fun B : Set Vertex =>
      if budgetOK n B P ∧ (∀ C ∈ metComponents B P, ∀ b, d.2 b ∉ fill C) then
        selectArea ((List.finRange 4).flatMap fun b => (detour B (d.1 b)).dropLast)
      else none := Measurable.ite ht.setOf hr measurable_const
  convert hm using 1
  funext B
  dsimp only [areaRouterData, P]

theorem measurable_windingRouter (K : ℕ) [MeasurableSpace (Option (List (Cell K)))] :
    Measurable fun z : Set (Cell K) × WindingSeed K => windingRouter K z.1 z.2 := by
  have hd := (measurable_windingLift K).prodMk (measurable_windingBase K 0)
  have hm := (measurable_windingRouterData K).comp
    (measurable_fst.prodMk (hd.comp measurable_snd))
  convert hm using 1
  funext z
  dsimp only [Function.comp_apply]
  unfold windingRouter windingRouterData winding windingCorrected
  split_ifs <;> rfl

theorem measurable_areaRouter (H : ℕ) (x : Vertex)
    [MeasurableSpace (Option (List Vertex))] :
    Measurable fun z : Set Vertex × AreaSeed H => areaRouter H x z.1 z.2 := by
  have hd := (Measurable.of_eval (measurable_areaSegment H x)).prodMk
    (Measurable.of_eval (measurable_anchor H x))
  have hm := (measurable_areaRouterData (H/64)).comp
    (measurable_fst.prodMk (hd.comp measurable_snd))
  convert hm using 1
  funext z
  dsimp only [Function.comp_apply, areaRouterData, areaRouter, areaCorrected, polygon, anchorsOK]
  exact (ite_eq_ite _ _ _).mpr trivial

end

theorem measurable_bool_field (A : Type*) :
    Measurable fun B : A → Bool => {a | B a = true} := by
  exact measurable_set_iff.mpr fun a =>
    (show Measurable (fun B : A → Bool => B a) from measurable_pi_apply a).eq_const true

theorem AllFieldRouterMeasurableStatement_holds :
    SFLean.Full.Routes.AllFieldRouterMeasurableStatement := by
  let : (K : ℕ) → MeasurableSpace (List (Cell K)) := fun _ => ⊤
  let : (K : ℕ) → MeasurableSpace (Option (List (Cell K))) := fun _ => ⊤
  unfold AllFieldRouterMeasurableStatement
  refine ⟨?_, ?_, ?_⟩
  · unfold routerMeasurable
    constructor
    · intro K hK
      constructor
      · intro B
        simpa only [Function.comp_def, id_eq] using
          (measurable_windingRouter K).comp (measurable_const.prodMk measurable_id)
      · have hf : Measurable fun F : Finset (Cell K) => (F : Set (Cell K)) :=
          measurable_finset_iff_measurable_set.mp measurable_id
        simpa only [Function.comp_def] using (measurable_windingRouter K).comp
          ((hf.comp measurable_fst).prodMk measurable_snd)
    · intro H hH x
      constructor
      · intro B
        simpa only [Function.comp_def, id_eq] using
          (measurable_areaRouter H x).comp (measurable_const.prodMk measurable_id)
      · have hf : Measurable fun F : Finset Vertex => (F : Set Vertex) :=
          measurable_finset_iff_measurable_set.mp measurable_id
        simpa only [Function.comp_def] using (measurable_areaRouter H x).comp
          ((hf.comp measurable_fst).prodMk measurable_snd)
  · intro K hK
    simpa only [Function.comp_def] using (measurable_windingRouter K).comp
      (((measurable_bool_field (Cell K)).comp measurable_fst).prodMk measurable_snd)
  · intro H hH x
    simpa only [Function.comp_def] using (measurable_areaRouter H x).comp
      (((measurable_bool_field Vertex).comp measurable_fst).prodMk measurable_snd)

end SFLean.Full.W.RTW084
