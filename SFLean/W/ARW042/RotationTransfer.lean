module

public import SFLean.Full.Area.RotationNodes

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Topology

namespace SFLean.Full.W.ARW042

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem continuous_rotatePath (Q : Orthogonal) : Continuous (rotatePath Q) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path × Time => Q (p.1 p.2))
  fun_prop

theorem measurable_seriesPath : Measurable seriesPath := by
  let F (w : Fin 3 → C(Time, ℝ)) : Path :=
    ⟨fun s => WithLp.toLp 2 (fun i => w i s), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (Fin 3 → C(Time, ℝ)) × Time =>
      WithLp.toLp 2 (fun i => p.1 i p.2))
    fun_prop
  exact hF.measurable.comp
    (Measurable.of_eval fun i => measurable_wienerPath.comp (measurable_pi_apply i))

theorem rotate_bridgePath (Q : Orthogonal) (t : Duration) (X Y : R3) (w : Path) :
    rotatePath Q (bridgePath t X Y w) = bridgePath t (Q X) (Q Y) (rotatePath Q w) := by
  ext s
  simp [rotatePath, bridgePath]

theorem WienerRotationTransferStatement_holds :
    SFLean.Full.Area.WienerRotationTransferStatement := by
  intro hvector hcoeff hseries hgaussian Q
  have hnoise := hcoeff hvector Q
  have hrot := (continuous_rotatePath Q).measurable
  refine ⟨hrot, ?_⟩
  unfold wiener3
  rw [Measure.map_map hrot measurable_seriesPath]
  calc
    noise3Law.map (rotatePath Q ∘ seriesPath) =
        noise3Law.map (seriesPath ∘ rotateNoise Q) := by
      apply Measure.map_congr
      filter_upwards [hseries hgaussian Q] with ξ hξ using hξ.symm
    _ = (noise3Law.map (rotateNoise Q)).map seriesPath :=
      (Measure.map_map measurable_seriesPath hnoise.measurable).symm
    _ = noise3Law.map seriesPath := by rw [hnoise.map_eq]

theorem BridgeRotationTransferStatement_holds :
    SFLean.Full.Area.BridgeRotationTransferStatement := by
  intro hwiener hbridge Q t X Y
  have hsource := hbridge t X Y
  have htarget := hbridge t (Q X) (Q Y)
  have hrot := hwiener Q
  refine ⟨(continuous_rotatePath Q).measurable, ?_⟩
  rw [← hsource.map_eq, Measure.map_map hrot.measurable hsource.measurable]
  calc
    wiener3.map (rotatePath Q ∘ bridgePath t X Y) =
        wiener3.map (bridgePath t (Q X) (Q Y) ∘ rotatePath Q) := by
      congr 1
      funext w
      exact rotate_bridgePath Q t X Y w
    _ = (wiener3.map (rotatePath Q)).map (bridgePath t (Q X) (Q Y)) :=
      (Measure.map_map htarget.measurable hrot.measurable).symm
    _ = singleBridge t (Q X) (Q Y) := by rw [hrot.map_eq, htarget.map_eq]

end SFLean.Full.W.ARW042
