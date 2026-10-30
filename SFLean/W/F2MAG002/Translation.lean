module

public import SFLean.Full.Fix2.MAG.ContainerNodes

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2MAG002
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.Fix2.MAG

def pathTranslation (N : ℕ) (offset : R3) :
    Paths.ContainerPath N ≃ₜ Paths.ContainerPath N :=
  Homeomorph.addRight (ContinuousMap.const Paths.Time (fun _ => offset))

theorem pathTranslation_apply (N : ℕ) (offset : R3) (x : Paths.ContainerPath N)
    (s : Paths.Time) (i : Fin N) :
    pathTranslation N offset x s i = x s i + offset := rfl

theorem euclideanPaths_translation (N : ℕ) (t : Duration) (X Y : Paths.Start N)
    (offset : R3) (w : Paths.Direction N → Paths.Noise) :
    pathTranslation N offset (Paths.euclideanPaths N t X Y w) =
      Paths.euclideanPaths N t (translatedStart offset X) (translatedStart offset Y) w := by
  apply ContinuousMap.ext
  intro s
  funext i
  apply PiLp.ext
  intro c
  change (X i c + s.val * (Y i c - X i c) +
    Real.sqrt (2 * t.val) * Paths.bridge (w (i,c)) s) + offset c =
      (X i c + offset c) + s.val * ((Y i c + offset c) - (X i c + offset c)) +
        Real.sqrt (2 * t.val) * Paths.bridge (w (i,c)) s
  ring

theorem euclideanBridge_translation (N : ℕ) (t : Duration) (X Y : Paths.Start N)
    (offset : R3) :
    (Paths.euclideanBridge N t X Y).map (pathTranslation N offset) =
      Paths.euclideanBridge N t (translatedStart offset X) (translatedStart offset Y) := by
  have hm := (pathTranslation N offset).continuous.measurable
  have hw : Paths.endpointWeight N t (translatedStart offset X) (translatedStart offset Y) =
      Paths.endpointWeight N t X Y := by
    simp only [Paths.endpointWeight, translatedStart, add_sub_add_right_eq_sub]
  have hn : (Paths.normalizedEuclideanBridge N t X Y).map (pathTranslation N offset) =
      Paths.normalizedEuclideanBridge N t (translatedStart offset X)
        (translatedStart offset Y) := by
    rw [Paths.normalizedEuclideanBridge,
      Measure.map_map hm (Paths.measurable_euclideanPaths N t X Y)]
    congr 1
    funext w
    exact euclideanPaths_translation N t X Y offset w
  rw [Paths.euclideanBridge, Measure.map_smul _ hm.aemeasurable, hn,
    Paths.euclideanBridge, hw]

theorem singleLeftSum_translation (N : ℕ) (m : ℕ) (center offset : R3)
    (x : Paths.ContainerPath N) (i : Fin N) :
    Paths.singleLeftSum m (center + offset)
      (Paths.containerParticlePath N (pathTranslation N offset x) i) =
    Paths.singleLeftSum m center (Paths.containerParticlePath N x i) := by
  simp only [Paths.singleLeftSum, Paths.containerParticlePath, ContinuousMap.coe_mk,
    pathTranslation_apply, add_sub_add_right_eq_sub]

theorem singleArea_translation (N : ℕ) (center offset : R3)
    (x : Paths.ContainerPath N) (i : Fin N) :
    Paths.singleArea (center + offset)
      (Paths.containerParticlePath N (pathTranslation N offset x) i) =
    Paths.singleArea center (Paths.containerParticlePath N x i) := by
  have hs : (fun m => Paths.singleLeftSum m (center + offset)
      (Paths.containerParticlePath N (pathTranslation N offset x) i)) =
      (fun m => Paths.singleLeftSum m center (Paths.containerParticlePath N x i)) :=
    funext fun m => singleLeftSum_translation N m center offset x i
  unfold Paths.singleArea
  rw [hs]

theorem euclideanArea_translation (N : ℕ) (center offset : R3)
    (x : Paths.ContainerPath N) :
    euclideanArea (center + offset) (pathTranslation N offset x) =
      euclideanArea center x := by
  simp only [euclideanArea, singleArea_translation]

end SFLean.Full.W.F2MAG002
