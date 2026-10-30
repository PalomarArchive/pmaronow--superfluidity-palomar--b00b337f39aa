module

public import SFLean.Full.Challenge.V2.CorrespondenceNormalOperators
public import SFLean.Full.Challenge.V2.CorrespondenceNormalPaths
public import SFLean.Full.Fix2.OP.Physical
public import SFLean.Full.Operators.HeatAssembly
public import SFLean.W.OPW009.Density
public import SFLean.W.OPW018.Torus
public import SFLean.W.OPW019.TorusCompact
public import SFLean.W.OPW031.WeightedHeat
public import SFLean.W.OPW033.Enumeration
public import SFLean.W.OPW035.GaussianLatticeHeat
public import SFLean.W.OPW036.TorusHeatMajorant
public import SFLean.W.OPW038.HeatComparison
public import SFLean.W.OPX003.FreeLevels
public import SFLean.W.NIX001.TraceBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace SFLean.Full.Contrib.CC01
open SFLean.Full.Operators SFLean.Full.Fix2.OP

theorem normal_closed_forms : TorusClosedFormsStatement :=
  torusClosedFormsFromV2 testLinearityV2 scalarInjectiveV2
    SFLean.Full.W.OPW018.TorusTwistComparisonStatement_holds
    SFLean.Full.W.OPW018.TorusClosedTwistTransferStatement_holds
    SFLean.Full.W.OPW018.TorusFormPairStatement_holds

theorem normal_operator : TorusOperatorStatement :=
  torusOperatorFromV2 normal_closed_forms (fun _ _ => formRepresentationV2)
    SFLean.Full.W.OPW019.TorusCompactEmbeddingStatement_holds

theorem normal_spectrum : TorusMinmaxSpectrumStatement :=
  torusMinmaxSpectrumFromV2 normal_closed_forms
    SFLean.Full.W.OPW019.TorusCompactEmbeddingStatement_holds
    infiniteFormDimensionV2 (fun _ _ => minmaxSpectrumV2)

theorem normal_heat : TorusHeatTraceStatement :=
  torusHeatTrace normal_closed_forms normal_spectrum
    SFLean.Full.W.OPW033.FreeTorusEnumerationStatement_holds
    SFLean.Full.W.OPX003.TorusFreeLevelComparisonStatement_holds
    SFLean.Full.W.OPW036.TorusHeatMajorantStatement_holds
    SFLean.Full.W.OPW035.GaussianLatticeHeatStatement_holds
    SFLean.Full.W.OPW018.TorusTwistComparisonStatement_holds
    SFLean.Full.W.OPW038.TorusTwistedHeatComparisonStatement_holds
    (fun _ _ => positiveHeat) (fun _ _ => SFLean.Full.W.OPW031.WeightedHeatFinitenessStatement_holds)

theorem normal_operator_semantics_core :
    SFLean.Full.Challenge.V2.Normal.OperatorSemanticsStatement := by
  intro N L a T hN ha hne
  refine ⟨SFLean.Full.W.NIX001.torus_law_agreement N L, ?_, ?_⟩
  · exact SFLean.Full.W.OPW009.TorusCarrierDensityStatement_holds N L a
      (torusGeometry N L a).1
  · intro ϑ
    obtain ⟨u, hu⟩ := normal_spectrum N hN L a ha hne ϑ
    have ho := normal_operator N L a ha ϑ
    have hh := normal_heat N hN L a ha hne ϑ T.val⁻¹ (inv_pos.mpr T.property)
    exact ⟨ho.1, ho.2.1, ho.2.2.2, hu.1, ⟨u, hu⟩, hh.1, hh.2.1⟩

end SFLean.Full.Contrib.CC01
