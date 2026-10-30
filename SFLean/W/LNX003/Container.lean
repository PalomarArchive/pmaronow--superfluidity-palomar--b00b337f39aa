module

public import SFLean.Full.NCRI.AreaInputs
public import SFLean.W.PATH001.AreaMidpoint
public import SFLean.W.PATH002.AreaIncrementBound
public import SFLean.W.PATH003.AreaConvergence
public import SFLean.W.PATH004.EndpointBound
public import SFLean.W.PATH005.Normalizer
public import SFLean.W.PATH006.ContainerArea
public import SFLean.W.PATH007.AreaBorel
public import SFLean.W.PATH007.AreaIncrement
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH020.HeadTail
public import SFLean.W.PATH021.SeriesSmallBall
public import SFLean.W.PATH022.Head
public import SFLean.W.PATH022.Tail

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LNX003

open SFLean.Full.Defs.Paths

theorem area_borel : AreaBorelStatement :=
  SFLean.Full.W.PATH007.AreaBorelStatement_holds

theorem area_midpoint : AreaMidpointStatement :=
  SFLean.Full.W.PATH001.AreaMidpointStatement_holds

theorem area_increment : AreaIncrementIdentityStatement :=
  SFLean.Full.W.PATH007.AreaIncrementIdentityStatement_holds

theorem area_increment_bound : AreaIncrementBoundStatement :=
  SFLean.Full.W.PATH002.AreaIncrementBoundStatement_holds

theorem area_convergence : AreaConvergenceStatement :=
  SFLean.Full.W.PATH003.AreaConvergenceStatement_holds

theorem area_endpoint_bound : AreaEndpointBoundStatement :=
  SFLean.Full.W.PATH004.AreaEndpointBoundStatement_holds

theorem bridge_small_ball : BridgeSmallBallStatement :=
  SFLean.Full.W.PATH021.SeriesSmallBallStatement_holds
    OAIBridge.gaussian_series
    SFLean.Full.W.PATH022.SeriesTailControlStatement_holds
    SFLean.Full.W.PATH022.SeriesHeadSmallStatement_holds
    SFLean.Full.W.PATH020.SeriesHeadTailIndependentStatement_holds

theorem container_mass_bounds
    (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : NCRI.Temperature)
    (hΩ : NCRI.geometric Ω) (hN : 1 ≤ N) (ha : 0 < a)
    (hne : (NCRI.configuration Ω N L a).Nonempty) :
    NCRI.mass Ω N L a T ≠ 0 ∧ NCRI.mass Ω N L a T ≠ ⊤ := by
  exact SFLean.Full.W.PATH005.ContainerNormalizerStatement_holds
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds bridge_small_ball
    N L a Ω (NCRI.beta T) hN ha hΩ.1 hΩ.2.1 hΩ.2.2 hne

theorem ContainerAreaL2Statement_holds : SFLean.Full.NCRI.ContainerAreaL2Statement := by
  intro Ω N L a T hΩ hN ha hne
  obtain ⟨hz, hf⟩ := container_mass_bounds Ω N L a T hΩ hN ha hne
  constructor
  · constructor
    change (NCRI.mass Ω N L a T)⁻¹ * NCRI.mass Ω N L a T = 1
    exact ENNReal.inv_mul_cancel hz hf
  · exact (SFLean.Full.W.PATH006.ContainerAreaStatement_holds
      area_borel area_midpoint area_increment area_increment_bound
      area_convergence area_endpoint_bound N L a Ω (NCRI.beta T) 0
      hN ha hΩ.1 hΩ.2.1 hΩ.2.2 hne hz hf).2.1

end SFLean.Full.W.LNX003
