module

public import SFLean.W.UFK12S.All
public import SFLean.W.UFK02S.BridgeSurvival

@[expose] public section

/-! The unit-rate free bridge disintegration in the `UFK12S` path-measure form,
obtained from the proved `UFK02S.euclidean_split` by forgetting the joining point. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK13O.Comp
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.UFK12S SFLean.Full.Defs.Paths

theorem map_bind {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) {K : A → Measure B} (hK : Measurable K)
    {f : B → C} (hf : Measurable f) :
    (μ.bind K).map f = μ.bind (fun a => (K a).map f) := by
  ext s hs
  have hK' : Measurable (fun a => (K a).map f) := (Measure.measurable_map f hf).comp hK
  rw [Measure.map_apply hf hs, Measure.bind_apply (hf hs) hK.aemeasurable]
  rw [Measure.bind_apply hs hK'.aemeasurable]
  apply lintegral_congr
  intro a
  exact (Measure.map_apply hf hs).symm

theorem bind_const_smul {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {K : A → Measure B} (hK : Measurable K) (c : ℝ≥0∞) :
    μ.bind (fun a => c • K a) = c • μ.bind K := by
  have hc : Measurable (fun a => c • K a) :=
    PATH018.measurable_weighted_measure (w := fun _ => c) measurable_const hK
  ext s hs
  rw [Measure.bind_apply hs hc.aemeasurable, Measure.smul_apply,
    Measure.bind_apply hs hK.aemeasurable, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul]
  exact lintegral_const_mul _ ((Measure.measurable_coe hs).comp hK)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem unit_bridge_eq (β : Duration) (X Y : Euclidean ι) :
    UFK02S.euclideanBridge ι β X Y = euclideanBridgeMeasure ι (fun _ => 1) β X Y := by
  rw [UFK02S.euclideanBridge, UFK02S.normalizedBridge_noise]
  rfl

theorem unit_disintegration (s t : Duration) (x z : Euclidean ι) :
    (euclideanBridgeMeasure ι (fun _ => 1) (addDuration s t) x z).map (splitPath s t) =
      (euclideanLaw ι).bind (fun y => (euclideanBridgeMeasure ι (fun _ => 1) s x y).prod
        (euclideanBridgeMeasure ι (fun _ => 1) t y z)) := by
  have hsplit : splitPath (X := Euclidean ι) s t =
      Prod.snd ∘ UFK02S.splitEuclidean ι s t := rfl
  have hl : Measurable (fun y => UFK02S.euclideanBridge ι s x y) :=
    (UFK02S.measurable_euclideanBridge ι s).of_uncurry_left
  have hr : Measurable (fun y => UFK02S.euclideanBridge ι t y z) :=
    (UFK02S.measurable_euclideanBridge ι t).of_uncurry_right
  let : ∀ y, IsFiniteMeasure (UFK02S.euclideanBridge ι s x y) :=
    fun y => UFK02S.euclideanBridge_finite ι s x y
  let : ∀ y, IsFiniteMeasure (UFK02S.euclideanBridge ι t y z) :=
    fun y => UFK02S.euclideanBridge_finite ι t y z
  have hprod := PATH012.measurable_family_prod hl hr
    (fun y => UFK02S.euclideanBridge_finite ι s x y)
    (fun y => UFK02S.euclideanBridge_finite ι t y z)
  have hatt := PATH012.measurable_family_attach hprod (fun _ => inferInstance)
  rw [← unit_bridge_eq, hsplit, ← Measure.map_map measurable_snd
    (UFK02S.continuous_splitEuclidean ι s t).measurable, UFK02S.euclidean_split,
    UFK02S.splitBridgeMeasure]
  change ((euclideanLaw ι).bind (fun y =>
    ((UFK02S.euclideanBridge ι s x y).prod (UFK02S.euclideanBridge ι t y z)).map
      (Prod.mk y))).map Prod.snd = _
  rw [map_bind _ hatt measurable_snd]
  congr 1
  funext y
  rw [Measure.map_map measurable_snd measurable_prodMk_left, unit_bridge_eq, unit_bridge_eq]
  exact Measure.map_id

end SFLean.Full.W.UFK13O.Comp
