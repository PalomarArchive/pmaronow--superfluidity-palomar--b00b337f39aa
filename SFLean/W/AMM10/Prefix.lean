module

public import SFLean.Full.Contrib.AMM.KernelLeaves
public import SFLean.W.AFC.Basic
public import OAI.Analysis.HardSphere.Bridges.BridgeMoment

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace SFLean.Full.W.AMM10
open SFLean.Full.Defs.Paths (Time R3)
open SFLean.Full.Thermal.Slab

def prefixPath (a : Time) (z : SinglePath) : SinglePath :=
  ⟨fun s => z (OAI.HardSphere.Wiener.prefixTime a s), by
    unfold OAI.HardSphere.Wiener.prefixTime
    fun_prop⟩

theorem prefixPath_continuous (a : Time) : Continuous (prefixPath a) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : SinglePath × Time =>
    p.1 (OAI.HardSphere.Wiener.prefixTime a p.2))
  unfold OAI.HardSphere.Wiener.prefixTime
  fun_prop

theorem motion_prefix (u : ℝ) (hu : 0 ≤ u) (y : R3) (a : Time) :
    (motion u y).map (prefixPath a) = motion (u*a.val) y := by
  have : IsProbabilityMeasure SFLean.Full.Defs.Paths.wiener := by
    change IsProbabilityMeasure OAI.HardSphere.Wiener.wiener
    infer_instance
  let P (f : Fin 3 → C(Time, ℝ)) := fun j =>
    OAI.HardSphere.Wiener.prefixMap a (f j)
  let S (f : Fin 3 → C(Time, ℝ)) := fun j => Real.sqrt a.val • f j
  have hP : Measurable P := by dsimp [P]; fun_prop
  have hS : Measurable S := by dsimp [S]; fun_prop
  have hmap : AFC.coordinateLaw.map P = AFC.coordinateLaw.map S := by
    unfold AFC.coordinateLaw
    rw [Measure.pi_map_pi (fun _ => (OAI.HardSphere.Wiener.prefixMap a).continuous.measurable.aemeasurable),
      Measure.pi_map_pi (fun _ => (show Measurable (fun f : C(Time, ℝ) =>
        Real.sqrt a.val • f) from by fun_prop).aemeasurable)]
    congr 1
    funext j
    exact OAI.HardSphere.Wiener.prefix_wiener_law a
  rw [AFC.motion_coordinate, Measure.map_map (prefixPath_continuous a).measurable
    (AFC.assemble_continuous u y).measurable]
  have hp : prefixPath a ∘ AFC.assemble u y = AFC.assemble u y ∘ P := by
    ext f s j
    rfl
  rw [hp, ← Measure.map_map (AFC.assemble_continuous u y).measurable hP,
    hmap, Measure.map_map (AFC.assemble_continuous u y).measurable hS,
    AFC.motion_coordinate]
  congr 1
  ext f s j
  change y j + Real.sqrt (2*u)*(Real.sqrt a.val*f j s) =
    y j + Real.sqrt (2*(u*a.val))*f j s
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ 2*u)]
  congr 3
  ring

end SFLean.Full.W.AMM10
