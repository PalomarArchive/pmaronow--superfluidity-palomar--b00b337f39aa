module

public import SFLean.Full.Slabs.Foundations
public import SFLean.Full.Defs.Paths.OAIBridge
public import SFLean.W.PATH005.Normalizer
public import SFLean.W.PATH009.GaussianLattice
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH020.HeadTail
public import SFLean.W.PATH021.SeriesSmallBall
public import SFLean.W.PATH022.Head
public import SFLean.W.PATH022.Tail
public import SFLean.W.PATH023.NormalizerPositive
public import SFLean.W.PATH024.Normalizer

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW032
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem bridge_small_ball : BridgeSmallBallStatement :=
  PATH021.SeriesSmallBallStatement_holds OAIBridge.gaussian_series
    PATH022.SeriesTailControlStatement_holds PATH022.SeriesHeadSmallStatement_holds
    PATH020.SeriesHeadTailIndependentStatement_holds

theorem NormalizerPositiveStatement_holds :
    SFLean.Full.Slabs.NormalizerPositiveStatement := by
  constructor
  · intro N L a h β
    exact PATH023.NormalizerPositiveStatement_holds
      PATH013.DomainMeasurableStatement_holds bridge_small_ball N L a β h
  · intro N L a Ω x₀ h β
    exact (PATH005.ContainerNormalizerStatement_holds
      PATH013.DomainMeasurableStatement_holds bridge_small_ball N L a Ω β
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).1

theorem NormalizerFiniteStatement_holds : SFLean.Full.Slabs.NormalizerFiniteStatement := by
  constructor
  · intro N L a h β
    exact PATH024.NormalizerFiniteStatement_holds
      PATH009.GaussianLatticeBoundStatement_holds OAIBridge.euclidean_endpoint N L a β h
  · intro N L a Ω x₀ h β
    exact (PATH005.ContainerNormalizerStatement_holds
      PATH013.DomainMeasurableStatement_holds bridge_small_ball N L a Ω β
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).2

theorem probability_of_mass {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (hzero : μ univ ≠ 0) (htop : μ univ ≠ ⊤) :
    IsProbabilityMeasure ((μ univ)⁻¹ • μ) := by
  constructor
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hzero htop]

theorem NormalizerNodeStatement_holds : SFLean.Full.Slabs.NormalizerNodeStatement := by
  intro hp hf
  constructor
  · intro N L a h β
    refine ⟨hp.1 N L a h β, hf.1 N L a h β, ?_⟩
    exact probability_of_mass (rawBose N L a β) (hp.1 N L a h β) (hf.1 N L a h β)
  · intro N L a Ω x₀ h β
    refine ⟨hp.2 N L a Ω x₀ h β, hf.2 N L a Ω x₀ h β, ?_⟩
    exact probability_of_mass (rawContainerBose N L a Ω β)
      (hp.2 N L a Ω x₀ h β) (hf.2 N L a Ω x₀ h β)

theorem NormalizerStatement_holds : SFLean.Full.Slabs.NormalizerStatement :=
  NormalizerNodeStatement_holds NormalizerPositiveStatement_holds NormalizerFiniteStatement_holds

end SFLean.Full.W.SLW032
