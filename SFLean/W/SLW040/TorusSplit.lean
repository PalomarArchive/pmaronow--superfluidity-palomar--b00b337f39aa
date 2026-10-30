module

public import SFLean.W.SLW040.BridgeTools

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.SLW040

open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem projected_splitPair (N : ℕ) (L : Length) (s t : Duration) (Y Z : Start N) :
    (projectedBridge N L (addDuration s t) Y Z).map (splitPair s t) =
      (configurationLebesgue N).bind
        (fun U => (projectedBridge N L s Y U).prod (projectedBridge N L t U Z)) := by
  have hp := (SFLean.Full.W.PATH012.continuous_projectedPath N L).measurable
  have hpp := hp.prodMap hp
  calc
    _ = ((euclideanBridge N (addDuration s t) Y Z).map (splitPair s t)).map
        (Prod.map (projectedPath N L) (projectedPath N L)) := by
      rw [projectedBridge, Measure.map_map (continuous_splitPair s t).measurable hp,
        Measure.map_map hpp (continuous_splitPair s t).measurable]
      congr 1
    _ = ((configurationLebesgue N).bind (fun U =>
        (euclideanBridge N s Y U).prod (euclideanBridge N t U Z))).map
          (Prod.map (projectedPath N L) (projectedPath N L)) := by rw [euclidean_splitPair]
    _ = _ := by
      rw [map_bind_eq _ _ (measurable_euclidean_product N s t Y Z) _ hpp]
      congr 1
      funext U
      letI := euclidean_finite N s Y U
      letI := euclidean_finite N t U Z
      exact (Measure.map_prod_map _ _ hp hp).symm

theorem torus_split_euclidean (N : ℕ) (L : Length) (s t : Duration) (Y Z : Start N) :
    (torusBridge N L (addDuration s t) Y Z).map (splitPair s t) =
      (configurationLebesgue N).bind
        (fun U => (projectedBridge N L s Y U).prod (torusBridge N L t U Z)) := by
  let K (k : Sector N) (U : Start N) :=
    (projectedBridge N L s Y U).prod (projectedBridge N L t U (liftedEndpoint N L Z k))
  have hK (k : Sector N) : Measurable (K k) :=
    SFLean.Full.W.PATH012.measurable_family_prod
      (measurable_projectedBridge_left N L s Y)
      (measurable_projectedBridge_right N L t (liftedEndpoint N L Z k))
      (fun U => projectedBridge_finite N L s Y U) (fun U => projectedBridge_finite N L t U _)
  change (Measure.sum (fun k => projectedBridge N L (addDuration s t) Y
    (liftedEndpoint N L Z k))).map (splitPair s t) = _
  rw [Measure.map_sum (continuous_splitPair s t).measurable.aemeasurable]
  simp_rw [projected_splitPair]
  rw [← bind_sum_right (configurationLebesgue N) K hK]
  congr 1
  funext U
  letI : ∀ k : Sector N, IsFiniteMeasure (projectedBridge N L t U (liftedEndpoint N L Z k)) :=
    fun k => projectedBridge_finite N L t U _
  exact (Measure.prod_sum_right _ _).symm

theorem torus_split_cube (N : ℕ) (L : Length) (s t : Duration) (Y Z : Start N) :
    (torusBridge N L (addDuration s t) Y Z).map (splitPair s t) =
      (startLaw N L).bind (fun U => (torusBridge N L s Y U).prod (torusBridge N L t U Z)) := by
  let K (U : Start N) := (projectedBridge N L s Y U).prod (torusBridge N L t U Z)
  have hK : Measurable K := measurable_mixed_product N L s t Y Z
  have hperiod (U : Start N) (k : Sector N) :
      torusBridge N L t (liftedEndpoint N L U k) Z = torusBridge N L t U Z :=
    SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds N L t _ _ U Z
      (SFLean.Full.W.PATH012.project_liftedEndpoint N L U k) rfl
  have he (k : Sector N) : ((startLaw N L).map (fun U => liftedEndpoint N L U k)).bind K =
      (startLaw N L).bind (fun U =>
        (projectedBridge N L s Y (liftedEndpoint N L U k)).prod (torusBridge N L t U Z)) := by
    rw [SFLean.Full.W.PATH018.bind_map_left _ (measurable_lift N L k) hK]
    simp only [Function.comp_def, K, hperiod]
  have hshift (k : Sector N) : Measurable (fun U =>
      (projectedBridge N L s Y (liftedEndpoint N L U k)).prod (torusBridge N L t U Z)) := by
    simpa only [Function.comp_def, K, hperiod] using hK.comp (measurable_lift N L k)
  rw [torus_split_euclidean]
  change (configurationLebesgue N).bind K = _
  rw [← SFLean.Full.W.PATH012.configurationLebesgue_tiling N L,
    Measure.bind_sum _ _ hK.aemeasurable]
  simp_rw [he]
  rw [← bind_sum_right _ _ hshift]
  congr 1
  funext U
  letI : ∀ k : Sector N, IsFiniteMeasure (projectedBridge N L t U (liftedEndpoint N L Z k)) :=
    fun k => projectedBridge_finite N L t U _
  letI : SFinite (torusBridge N L t U Z) := by
    change SFinite (Measure.sum (fun k => projectedBridge N L t U (liftedEndpoint N L Z k)))
    infer_instance
  exact (Measure.prod_sum_left _ _).symm

theorem torus_paste_cube (N : ℕ) (L : Length) (G : Gas N (Torus L))
    (s t : Duration) (Y Z : Start N) :
    ((startLaw N L).bind
      (fun U => (torusBridge N L s Y U).prod (torusBridge N L t U Z))).map
        (identityPaste G s t) = torusBridge N L (addDuration s t) Y Z := by
  haveI : Fact (0 < L.val) := ⟨L.property⟩
  rw [← torus_split_cube, Measure.map_map (measurable_identityPaste G s t)
    (continuous_splitPair s t).measurable]
  have he : identityPaste G s t ∘ splitPair s t = id := funext (identityPaste_splitPair G s t)
  rw [he, Measure.map_id]

end SFLean.Full.W.SLW040
