module

public import SFLean.Full.Contrib.AMM.KernelLeaves
public import SFLean.W.PATH020.HeadTail
public import SFLean.W.PATH021.SeriesSmallBall
public import SFLean.W.PATH022.Head
public import SFLean.W.PATH022.Tail
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM14
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab (Geometry Spatial KernelJob)

def segment (y z : R3) (a : Time) : R3 := (1-a.val) • y + a.val • z

def unitTube (y z : R3) : Set (ContainerPath 1) :=
  {w | ∀ a : Time, ‖w a 0 - segment y z a‖ < 1}

def tubeNoise : Set (Direction 1 → Noise) :=
  {ω | ∀ d, ‖bridge (ω d)‖ < 1/3/Real.sqrt 12}

def tubeMass : ℝ≥0∞ := independentNoise 1 tubeNoise

theorem tubeMass_pos : 0 < tubeMass := by
  apply PATH021.independent_bridge_small
  apply PATH021.scalar_bridge_small_ball OAIBridge.gaussian_series
    PATH022.SeriesTailControlStatement_holds PATH022.SeriesHeadSmallStatement_holds
    PATH020.SeriesHeadTailIndependentStatement_holds
  positivity

theorem tubeMass_ne_top : tubeMass ≠ ⊤ := by
  letI : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  letI : IsProbabilityMeasure (independentNoise 1) := by unfold independentNoise; infer_instance
  exact measure_ne_top _ _

theorem euclideanPaths_mem_unitTube (β : Duration) (hβ : β.val ≤ 6)
    (y z : R3) (ω : Direction 1 → Noise) (hω : ω ∈ tubeNoise) :
    euclideanPaths 1 β (fun _ => y) (fun _ => z) ω ∈ unitTube y z := by
  intro a
  apply PATH021.norm_lt_of_coordinates _ 1 (by norm_num)
  intro c
  have hs : 0 < Real.sqrt 12 := by positivity
  have hscale : Real.sqrt (2*β.val) ≤ Real.sqrt 12 :=
    Real.sqrt_le_sqrt (by linarith)
  have hb : |bridge (ω (0,c)) a| ≤ 1/3/Real.sqrt 12 :=
    (ContinuousMap.norm_coe_le_norm _ _).trans (hω (0,c)).le
  have he : (euclideanPaths 1 β (fun _ => y) (fun _ => z) ω a 0 - segment y z a) c =
      Real.sqrt (2*β.val)*bridge (ω (0,c)) a := by
    change y c + a.val*(z c-y c) + Real.sqrt (2*β.val)*bridge (ω (0,c)) a -
      ((1-a.val)*y c+a.val*z c) = _
    ring
  rw [he, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (2*β.val)*(1/3/Real.sqrt 12) :=
      mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 12*(1/3/Real.sqrt 12) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = 1/3 := by field_simp

theorem uniform_unitTube (β : Duration) (hβ : β.val ≤ 6) (y z : R3) :
    tubeMass ≤ normalizedEuclideanBridge 1 β (fun _ => y) (fun _ => z) (unitTube y z) := by
  calc
    tubeMass ≤ independentNoise 1
        ((euclideanPaths 1 β (fun _ => y) (fun _ => z)) ⁻¹' unitTube y z) :=
      measure_mono (fun ω hω => euclideanPaths_mem_unitTube β hβ y z ω hω)
    _ ≤ _ := Measure.le_map_apply (μ := independentNoise 1)
      (measurable_euclideanPaths 1 β (fun _ => y) (fun _ => z)).aemeasurable (unitTube y z)

theorem tube_kernel_lower (β : Duration) (hβ : β.val ≤ 6) (y z : R3)
    (U : Set (ContainerPath 1)) (hU : unitTube y z ⊆ U) :
    endpointWeight 1 β (fun _ => y) (fun _ => z)*tubeMass ≤
      euclideanBridge 1 β (fun _ => y) (fun _ => z) U := by
  change _ ≤ endpointWeight 1 β (fun _ => y) (fun _ => z)*
    normalizedEuclideanBridge 1 β (fun _ => y) (fun _ => z) U
  exact mul_le_mul_right ((uniform_unitTube β hβ y z).trans (measure_mono hU)) _

end SFLean.Full.W.AMM14
