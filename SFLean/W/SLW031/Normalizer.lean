module

public import SFLean.W.SLW031.RawMass
public import SFLean.W.PATH005.Normalizer
public import SFLean.W.PATH009.GaussianLattice
public import SFLean.W.PATH020.HeadTail
public import SFLean.W.PATH021.SeriesSmallBall
public import SFLean.W.PATH022.Tail
public import SFLean.W.PATH022.Head
public import SFLean.W.PATH023.NormalizerPositive
public import SFLean.W.PATH024.Normalizer
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW031
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem bridgeSmallBall : BridgeSmallBallStatement :=
  SFLean.Full.W.PATH021.SeriesSmallBallStatement_holds OAIBridge.gaussian_series
    SFLean.Full.W.PATH022.SeriesTailControlStatement_holds
    SFLean.Full.W.PATH022.SeriesHeadSmallStatement_holds
    SFLean.Full.W.PATH020.SeriesHeadTailIndependentStatement_holds

theorem physical_normalizers : Physical fun _ _ _ _ G =>
    ∀ β : Duration, G.Z β ≠ 0 ∧ G.Z β ≠ ⊤ := by
  constructor
  · intro N L a hs β
    exact ⟨SFLean.Full.W.PATH023.NormalizerPositiveStatement_holds
        SFLean.Full.W.PATH013.DomainMeasurableStatement_holds bridgeSmallBall N L a β hs,
      SFLean.Full.W.PATH024.NormalizerFiniteStatement_holds
        SFLean.Full.W.PATH009.GaussianLatticeBoundStatement_holds OAIBridge.euclidean_endpoint
        N L a β hs⟩
  · intro N L a Ω x₀ hs β
    exact SFLean.Full.W.PATH005.ContainerNormalizerStatement_holds
      SFLean.Full.W.PATH013.DomainMeasurableStatement_holds bridgeSmallBall
      N L a Ω β hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2

theorem finite_physical_cutMeasure : Physical fun _ _ _ _ G =>
    IsFiniteMeasure (cutMeasure G) := by
  constructor
  · intro N L a _
    letI : IsFiniteMeasure (startLaw N L) := ⟨SFLean.Full.W.PATH024.startLaw_finite N L⟩
    change IsFiniteMeasure (((startLaw N L).map (projectConfiguration N L)).restrict (allowed N L a))
    infer_instance
  · intro N L a Ω x₀ hs
    constructor
    change ((configurationLebesgue N).restrict (containerAllowed N L a Ω)) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact SFLean.Full.W.PATH005.container_allowed_measure_lt_top N L a Ω hs.2.2.2.1

end SFLean.Full.W.SLW031
