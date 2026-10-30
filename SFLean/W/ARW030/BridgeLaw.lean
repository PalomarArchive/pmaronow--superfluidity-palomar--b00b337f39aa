module

public import SFLean.Full.Area.PartitionNodes

@[expose] public section

noncomputable section
open MeasureTheory
open SFLean.Full.Defs.Paths SFLean.Full.Area

namespace SFLean.Full.W.ARW030

/-- Reindex three scalar coefficient sequences as the directions of one particle. -/
def liftNoise (ξ : Noise3) : Direction 1 → Noise := fun d => ξ d.2

theorem liftNoise_preserving :
    MeasurePreserving liftNoise noise3Law (independentNoise 1) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  convert measurePreserving_piCongrLeft (fun _ : Direction 1 => noiseLaw)
    (Equiv.uniqueProd (Fin 3) (Fin 1)).symm using 1
  · ext ξ d j
    simp [liftNoise, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.uniqueProd]
  · rfl
  · rfl

theorem measurable_seriesPath : Measurable seriesPath := by
  let F (b : Fin 3 → C(Time, ℝ)) : Path :=
    ⟨fun s => WithLp.toLp 2 (fun i => b i s), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (Fin 3 → C(Time, ℝ)) × Time =>
      WithLp.toLp 2 (fun i => p.1 i p.2))
    fun_prop
  exact hF.measurable.comp
    (Measurable.of_eval fun i => measurable_wienerPath.comp (measurable_pi_apply i))

theorem continuous_bridgePath (t : Duration) (X Y : R3) :
    Continuous (bridgePath t X Y) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path × Time =>
    X + p.2.val • (Y-X) + Real.sqrt (2*t.val) • (p.1 p.2-p.2.val • p.1 oneTime))
  fun_prop

theorem continuous_particlePath :
    Continuous (fun z : ContainerPath 1 => containerParticlePath 1 z 0) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath 1 × Time => p.1 p.2 0)
  fun_prop

theorem bridgePath_seriesPath (t : Duration) (X Y : R3) (ξ : Noise3) :
    bridgePath t X Y (seriesPath ξ) =
      containerParticlePath 1 (euclideanPaths 1 t (fun _ => X) (fun _ => Y)
        (liftNoise ξ)) 0 := by
  ext s i
  change X i + s.val * (Y i-X i) +
      Real.sqrt (2*t.val) * (wienerPath (ξ i) s-s.val * wienerPath (ξ i) oneTime) =
    X i + s.val * (Y i-X i) + Real.sqrt (2*t.val) * bridge (ξ i) s
  simp only [bridge, ContinuousMap.sub_apply, ContinuousMap.smul_apply, timeMap,
    ContinuousMap.coe_mk, smul_eq_mul]
  ring

theorem BridgeLawRepresentationStatement_holds :
    SFLean.Full.Area.BridgeLawRepresentationStatement := by
  intro t X Y
  refine ⟨(continuous_bridgePath t X Y).measurable, ?_⟩
  unfold wiener3 singleBridge normalizedEuclideanBridge
  rw [Measure.map_map (continuous_bridgePath t X Y).measurable measurable_seriesPath,
    Measure.map_map continuous_particlePath.measurable
      (measurable_euclideanPaths 1 t (fun _ => X) (fun _ => Y))]
  rw [← liftNoise_preserving.map_eq,
    Measure.map_map
      (continuous_particlePath.measurable.comp
        (measurable_euclideanPaths 1 t (fun _ => X) (fun _ => Y)))
      liftNoise_preserving.measurable]
  congr 1
  funext ξ
  exact bridgePath_seriesPath t X Y ξ

end SFLean.Full.W.ARW030
