module

public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section

open MeasureTheory

namespace SFLean.Full.W.PATH016

open SFLean.Full.Defs.Paths
open SFLean.Full.Defs.Paths.OAIBridge

theorem single_particle_noise_law :
    (independentNoise 1).map (fun ω c => ω (0, c)) =
      Measure.pi (fun _ : Fin 3 => noiseLaw) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  exact Measure.pi_map_piCongrLeft (Equiv.uniqueProd (Fin 3) (Fin 1))
    (fun _ : Fin 3 => noiseLaw)

theorem single_particle_bridge_law :
    (independentNoise 1).map
      (fun ω c => OAI.HardSphere.Wiener.bridge (ω (0, c))) =
        OAI.HardSphere.Bridge.law := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have hcoordinate : Measurable (fun ω : Direction 1 → Noise => fun c : Fin 3 => ω (0, c)) :=
    Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hbridge : Measurable (fun ω : Fin 3 → Noise =>
      fun c => OAI.HardSphere.Wiener.bridge (ω c)) :=
    Measurable.of_eval (fun c =>
      OAI.HardSphere.Wiener.measurable_bridge.comp (measurable_pi_apply c))
  rw [show (fun ω : Direction 1 → Noise =>
        fun c => OAI.HardSphere.Wiener.bridge (ω (0, c))) =
      (fun ω : Fin 3 → Noise => fun c => OAI.HardSphere.Wiener.bridge (ω c)) ∘
        (fun ω => fun c => ω (0, c)) from rfl,
    ← Measure.map_map hbridge hcoordinate, single_particle_noise_law,
    Measure.pi_map_pi (fun _ => OAI.HardSphere.Wiener.measurable_bridge.aemeasurable)]
  rfl

theorem continuous_forget_particle :
    Continuous (fun z : ContainerPath 1 =>
      forgetEuclidean (containerParticlePath 1 z 0)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath 1 × Time => fun c => p.1 p.2 0 c)
  fun_prop

theorem PhysicalBridgeLawCorrespondenceStatement_holds :
    SFLean.Full.Defs.Paths.OAIBridge.PhysicalBridgeLawCorrespondenceStatement := by
  intro β X Y
  have hbridge : Measurable (fun ω : Direction 1 → Noise =>
      fun c => OAI.HardSphere.Wiener.bridge (ω (0, c))) :=
    Measurable.of_eval (fun c =>
      OAI.HardSphere.Wiener.measurable_bridge.comp (measurable_pi_apply (0, c)))
  have hpath : (fun z => forgetEuclidean (containerParticlePath 1 z 0)) ∘
      euclideanPaths 1 β (fun _ => X) (fun _ => Y) =
      OAI.HardSphere.Bridge.leg β.val (fun c => X c) (fun c => Y c) ∘
        (fun ω c => OAI.HardSphere.Wiener.bridge (ω (0, c))) := by
    funext ω
    exact physical_bridge_correspondence β X Y ω
  rw [normalizedEuclideanBridge,
    Measure.map_map continuous_forget_particle.measurable
      (measurable_euclideanPaths 1 β (fun _ => X) (fun _ => Y)),
    hpath,
    ← Measure.map_map (OAI.HardSphere.Bridge.leg_continuous β.val
      (fun c => X c) (fun c => Y c)).measurable hbridge,
    single_particle_bridge_law]

end SFLean.Full.W.PATH016
