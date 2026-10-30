module

public import SFLean.Full.NCRI.InsertionRefinements
public import SFLean.W.PATH016.PhysicalBridgeLaw
public import OAI.Analysis.HardSphere.Bridges.EarlyTorusHit

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.LNX028

open SFLean.Full.NCRI
open SFLean.Full.NCRI.Local

def euclideanLeg (β : Duration) (y z : R3) (b : OAI.HardSphere.Bridge.Noise) : Path :=
  ⟨fun s => WithLp.toLp 2
    (OAI.HardSphere.Bridge.leg β.val (fun c => y c) (fun c => z c) b s), by
      apply (PiLp.continuous_toLp 2 _).comp
      exact (OAI.HardSphere.Bridge.leg β.val (fun c => y c) (fun c => z c) b).continuous⟩

theorem continuous_euclideanLeg (β : Duration) (y z : R3) :
    Continuous (euclideanLeg β y z) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply (PiLp.continuous_toLp 2 _).comp
  change Continuous (fun p : OAI.HardSphere.Bridge.Noise × Time =>
    OAI.HardSphere.Bridge.leg β.val (fun c => y c) (fun c => z c) p.1 p.2)
  unfold OAI.HardSphere.Bridge.leg OAI.HardSphere.Bridge.mean
  change Continuous (fun p : OAI.HardSphere.Bridge.Noise × Time => fun c : Fin 3 =>
    (1-p.2.val)*y c+p.2.val*z c+Real.sqrt (2*β.val)*p.1 c p.2)
  fun_prop

theorem euclideanLeg_injective (β : Duration) (y z : R3) :
    Function.Injective (euclideanLeg β y z) := by
  intro a b h
  funext c
  ext s
  have he := congrArg (fun w : Path => w s c) h
  change _ + Real.sqrt (2 * β.val) * a c s =
    _ + Real.sqrt (2 * β.val) * b c s at he
  exact (mul_left_cancel₀ (Real.sqrt_pos.2
    (mul_pos (by norm_num) β.property)).ne') (add_left_cancel he)

theorem bridgeLaw_eq (β : Duration) (y z : R3) :
    bridgeLaw β y z = OAI.HardSphere.Bridge.law.map (euclideanLeg β y z) := by
  have hcoord : Measurable (fun b : SFLean.Full.Defs.Paths.Direction 1 →
      SFLean.Full.Defs.Paths.Noise =>
        fun c => OAI.HardSphere.Wiener.bridge (b (0,c))) :=
    Measurable.of_eval (fun c =>
      OAI.HardSphere.Wiener.measurable_bridge.comp (measurable_pi_apply (0,c)))
  have hp : Measurable (fun w : SFLean.Full.Defs.Paths.ContainerPath 1 =>
      SFLean.Full.Defs.Paths.containerParticlePath 1 w 0) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : SFLean.Full.Defs.Paths.ContainerPath 1 × Time => p.1 p.2 0)
    fun_prop
  have he : (fun w => SFLean.Full.Defs.Paths.containerParticlePath 1 w 0) ∘
      SFLean.Full.Defs.Paths.euclideanPaths 1 β (fun _ => y) (fun _ => z) =
      euclideanLeg β y z ∘ (fun b c => OAI.HardSphere.Wiener.bridge (b (0,c))) := by
    funext b
    ext s c
    have h := SFLean.Full.Defs.Paths.OAIBridge.physical_bridge_correspondence β y z b
    exact congrArg (fun w : C(Time, Fin 3 → ℝ) => w s c) h
  unfold bridgeLaw SFLean.Full.Defs.Paths.singleBridge
    SFLean.Full.Defs.Paths.normalizedEuclideanBridge
  rw [Measure.map_map hp (SFLean.Full.Defs.Paths.measurable_euclideanPaths _ _ _ _), he,
    ← Measure.map_map (continuous_euclideanLeg β y z).measurable hcoord,
    SFLean.Full.W.PATH016.single_particle_bridge_law]

theorem bridgeLaw_apply (β : Duration) (y z : R3) (A : Set Path) :
    bridgeLaw β y z A = OAI.HardSphere.Bridge.law (euclideanLeg β y z ⁻¹' A) := by
  rw [bridgeLaw_eq]
  exact ((continuous_euclideanLeg β y z).measurableEmbedding
    (euclideanLeg_injective β y z)).map_apply _ _

theorem coordinate_norm_le (x : R3) : ‖(fun c => x c)‖ ≤ ‖x‖ := by
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 (fun c => PiLp.norm_apply_le x c)

theorem coordinate_sub_norm_le (x y : R3) :
    ‖(fun c => x c) - (fun c => y c)‖ ≤ ‖x-y‖ := coordinate_norm_le (x-y)

end SFLean.Full.W.LNX028
