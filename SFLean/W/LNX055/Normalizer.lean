module

public import SFLean.Full.NCRI.PhysicalNodes
public import SFLean.Full.Defs.Paths.OAIBridge
public import SFLean.W.PATH005.Normalizer
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH020.HeadTail
public import SFLean.W.PATH021.SeriesSmallBall
public import SFLean.W.PATH022.Head
public import SFLean.W.PATH022.Tail

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.LNX055
open SFLean.Full.NCRI

theorem bridge_small_ball : SFLean.Full.Defs.Paths.BridgeSmallBallStatement :=
  PATH021.SeriesSmallBallStatement_holds
    SFLean.Full.Defs.Paths.OAIBridge.gaussian_series
    PATH022.SeriesTailControlStatement_holds PATH022.SeriesHeadSmallStatement_holds
    PATH020.SeriesHeadTailIndependentStatement_holds

theorem NormalizerStatement_holds : SFLean.Full.NCRI.NormalizerStatement := by
  intro Ω L a N T hΩ hN ha hcfg
  obtain ⟨hzero, hfinite⟩ := PATH005.ContainerNormalizerStatement_holds
    PATH013.DomainMeasurableStatement_holds bridge_small_ball
    N L a Ω (beta T) hN ha hΩ.1 hΩ.2.1 hΩ.2.2 hcfg
  refine ⟨hzero, hfinite, ?_⟩
  constructor
  change (mass Ω N L a T)⁻¹ * mass Ω N L a T = 1
  exact ENNReal.inv_mul_cancel hzero hfinite

end SFLean.Full.W.LNX055
