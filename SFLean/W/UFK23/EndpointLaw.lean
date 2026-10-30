module

public import SFLean.Full.Contrib.UFK23.EndpointBridge
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK23

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.UFK23

variable {ι : Type} [Fintype ι]

theorem endpointNoise_measurable : Measurable (endpointNoise ι) := by
  unfold endpointNoise
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro i
  exact ((ContinuousMap.measurable_eval Defs.Paths.oneTime).comp
    Defs.Paths.measurable_wienerPath).comp (measurable_pi_apply i)

theorem endpointNoise_law :
    Measure.map (endpointNoise ι) (bridgeNoiseLaw ι) =
      stdGaussian (Euclidean ι) := by
  let terminal : Defs.Paths.Noise → ℝ := fun ω => ω (.inl ())
  have hterminal : Measure.map terminal (Defs.Paths.noiseLaw) = gaussianReal 0 1 := by
    change Measure.map (fun ω : Defs.Paths.Noise => ω (.inl ()))
      OAI.HardSphere.Wiener.law = gaussianReal 0 1
    exact (OAI.HardSphere.Wiener.coordinate_preserving (.inl ())).map_eq
  have hcoord (i : ι) :
      Measure.map (fun ω : Defs.Paths.Noise =>
        Defs.Paths.wienerPath ω Defs.Paths.oneTime) (Defs.Paths.noiseLaw) =
          gaussianReal 0 1 := by
    have heq : (fun ω : Defs.Paths.Noise =>
        Defs.Paths.wienerPath ω Defs.Paths.oneTime) = terminal := by
      funext ω
      rw [show Defs.Paths.wienerPath = OAI.HardSphere.Wiener.path from rfl]
      exact OAI.HardSphere.Wiener.path_at_one ω
    rw [heq]
    exact hterminal
  have hpi :
      Measure.map (fun ω : ι → Defs.Paths.Noise =>
        fun i => Defs.Paths.wienerPath (ω i) Defs.Paths.oneTime)
        (Measure.pi fun _ : ι => Defs.Paths.noiseLaw) =
      Measure.pi fun _ : ι => gaussianReal 0 1 := by
    have hmeas : Measurable (fun ω : Defs.Paths.Noise =>
        Defs.Paths.wienerPath ω Defs.Paths.oneTime) :=
      (ContinuousMap.measurable_eval Defs.Paths.oneTime).comp Defs.Paths.measurable_wienerPath
    rw [Measure.pi_map_pi
      (hμ := fun i => by rw [hcoord i]; infer_instance)
      (fun _ => hmeas.aemeasurable)]
    exact congrArg Measure.pi (funext hcoord)
  calc
    Measure.map (endpointNoise ι) (bridgeNoiseLaw ι) =
        Measure.map (WithLp.toLp 2)
          (Measure.map (fun ω : ι → Defs.Paths.Noise =>
            fun i => Defs.Paths.wienerPath (ω i) Defs.Paths.oneTime)
            (Measure.pi fun _ : ι => Defs.Paths.noiseLaw)) := by
      unfold endpointNoise bridgeNoiseLaw
      have hF : Measurable (fun ω : ι → Defs.Paths.Noise =>
          fun i => Defs.Paths.wienerPath (ω i) Defs.Paths.oneTime) := by
        apply Measurable.of_eval
        intro i
        exact ((ContinuousMap.measurable_eval Defs.Paths.oneTime).comp
          Defs.Paths.measurable_wienerPath).comp (measurable_pi_apply i)
      rw [Measure.map_map (PiLp.continuous_toLp 2 _).measurable hF]
      rfl
    _ = Measure.map (WithLp.toLp 2)
        (Measure.pi fun _ : ι => gaussianReal 0 1) := by rw [hpi]
    _ = stdGaussian (Euclidean ι) := ProbabilityTheory.map_pi_eq_stdGaussian

end SFLean.Full.W.UFK23
