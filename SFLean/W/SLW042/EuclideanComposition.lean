module

public import SFLean.W.SLW042.BinaryGeometry
public import SFLean.W.PATH012.Splitting
public import SFLean.W.PATH018.Split
public import SFLean.W.PATH030.MeasureTools

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW042
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem euclidean_free_composition (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (x₀ : R3)
    (s t : Duration) (Y Z : Start N) :
    ((configurationLebesgue N).bind (fun U =>
      (euclideanBridge N s Y U).prod (euclideanBridge N t U Z))).map
        (concatPaths (containerGas N L a Ω x₀) s t) = euclideanBridge N (addDuration s t) Y Z := by
  let G := containerGas N L a Ω x₀
  let F : Start N → Measure (ContainerPath N × ContainerPath N) := fun U =>
    (euclideanBridge N s Y U).prod (euclideanBridge N t U Z)
  have hF : Measurable F := SFLean.Full.W.PATH012.measurable_family_prod
    (SFLean.Full.W.PATH030.measurable_euclideanBridge N s).of_uncurry_left
    (SFLean.Full.W.PATH030.measurable_euclideanBridge N t).of_uncurry_right
    (fun U => SFLean.Full.W.PATH012.euclideanBridge_finite N s Y U)
    (fun U => SFLean.Full.W.PATH012.euclideanBridge_finite N t U Z)
  letI (U : Start N) : IsFiniteMeasure (euclideanBridge N s Y U) :=
    SFLean.Full.W.PATH012.euclideanBridge_finite N s Y U
  letI (U : Start N) : IsFiniteMeasure (euclideanBridge N t U Z) :=
    SFLean.Full.W.PATH012.euclideanBridge_finite N t U Z
  have hA : Measurable (fun U => (F U).map (Prod.mk U)) :=
    SFLean.Full.W.PATH012.measurable_family_attach hF (fun _ => inferInstance)
  have hc := measurable_concatPaths G s t
  have hh : Measurable (fun q : SplitSpace N => concatPaths G s t q.2) := hc.comp measurable_snd
  have hs := SFLean.Full.W.PATH018.euclidean_split N s t Y Z
  change ((configurationLebesgue N).bind F).map (concatPaths G s t) = _
  calc
    ((configurationLebesgue N).bind F).map (concatPaths G s t) =
        (configurationLebesgue N).bind (fun U => (F U).map (concatPaths G s t)) :=
      SFLean.Full.W.PATH030.map_bind_eq _ _ hF _ hc
    _ = (splitBridgeMeasure N s t Y Z).map (fun q => concatPaths G s t q.2) := by
      rw [splitBridgeMeasure, SFLean.Full.W.PATH030.map_bind_eq _ _ hA _ hh]
      congr 1
      funext U
      rw [Measure.map_map hh measurable_prodMk_left]
      rfl
    _ = ((euclideanBridge N (addDuration s t) Y Z).map (splitEuclidean N s t)).map
        (fun q => concatPaths G s t q.2) := by rw [hs]
    _ = euclideanBridge N (addDuration s t) Y Z := by
      rw [Measure.map_map hh (SFLean.Full.W.PATH012.continuous_splitEuclidean N s t).measurable]
      have he : (fun q : SplitSpace N => concatPaths G s t q.2) ∘ splitEuclidean N s t = id := by
        funext x
        exact concatPaths_splitPaths G s t x
      rw [he, Measure.map_id]

theorem projected_euclidean_composition (N : ℕ) (L : Length) (a : ℝ)
    (s t : Duration) (Y Z : Start N) :
    (configurationLebesgue N).bind (fun U =>
      (((euclideanBridge N s Y U).map (projectedPath N L)).prod
        ((euclideanBridge N t U Z).map (projectedPath N L))).map
          (concatPaths (torusGas N L a) s t)) =
      (euclideanBridge N (addDuration s t) Y Z).map (projectedPath N L) := by
  let G := torusGas N L a
  let F : Start N → Measure (ContainerPath N × ContainerPath N) := fun U =>
    (euclideanBridge N s Y U).prod (euclideanBridge N t U Z)
  let Q : ContainerPath N × ContainerPath N → ConfigurationPath N L := fun p =>
    concatPaths G s t (projectedPath N L p.1, projectedPath N L p.2)
  have hp := (SFLean.Full.W.PATH012.continuous_projectedPath N L).measurable
  have hq : Measurable Q := (measurable_concatPaths G s t).comp
    ((hp.comp measurable_fst).prodMk (hp.comp measurable_snd))
  have hF : Measurable F := SFLean.Full.W.PATH012.measurable_family_prod
    (SFLean.Full.W.PATH030.measurable_euclideanBridge N s).of_uncurry_left
    (SFLean.Full.W.PATH030.measurable_euclideanBridge N t).of_uncurry_right
    (fun U => SFLean.Full.W.PATH012.euclideanBridge_finite N s Y U)
    (fun U => SFLean.Full.W.PATH012.euclideanBridge_finite N t U Z)
  letI (U : Start N) : IsFiniteMeasure (euclideanBridge N s Y U) :=
    SFLean.Full.W.PATH012.euclideanBridge_finite N s Y U
  letI (U : Start N) : IsFiniteMeasure (euclideanBridge N t U Z) :=
    SFLean.Full.W.PATH012.euclideanBridge_finite N t U Z
  have hA : Measurable (fun U => (F U).map (Prod.mk U)) :=
    SFLean.Full.W.PATH012.measurable_family_attach hF (fun _ => inferInstance)
  have hh : Measurable (fun q : SplitSpace N => Q q.2) := hq.comp measurable_snd
  calc
    _ = (configurationLebesgue N).bind (fun U => (F U).map Q) := by
      congr 1
      funext U
      rw [Measure.map_prod_map _ _ hp hp,
        Measure.map_map (measurable_concatPaths G s t) (hp.prodMap hp)]
      rfl
    _ = (splitBridgeMeasure N s t Y Z).map (fun q => Q q.2) := by
      rw [splitBridgeMeasure, SFLean.Full.W.PATH030.map_bind_eq _ _ hA _ hh]
      congr 1
      funext U
      rw [Measure.map_map hh measurable_prodMk_left]
      rfl
    _ = ((euclideanBridge N (addDuration s t) Y Z).map (splitEuclidean N s t)).map
        (fun q => Q q.2) := by rw [SFLean.Full.W.PATH018.euclidean_split]
    _ = _ := by
      rw [Measure.map_map hh (SFLean.Full.W.PATH012.continuous_splitEuclidean N s t).measurable]
      congr 1
      funext x
      exact concatPaths_splitPaths G s t (projectedPath N L x)

end SFLean.Full.W.SLW042
