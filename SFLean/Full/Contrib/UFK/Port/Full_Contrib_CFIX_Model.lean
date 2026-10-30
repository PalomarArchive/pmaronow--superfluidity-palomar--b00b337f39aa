module

public import SFLean.Full.Contrib.CFIX.Model
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CFIX


open MeasureTheory Set
open scoped ENNReal BigOperators Topology

open SFLean.Full.Thermal.Energy

/-- The physical Gibbs law uses the symmetric compact smooth closure. -/
def P_Contrib_CFIX_EquilibriumDictionaryStatementV3 : Prop :=
  _root_.SFLean.Full.Contrib.CCAL.ConfigurationLawStatement → _root_.SFLean.Full.Contrib.CFIX.ContainerJetDictionaryStatementV3 →
  SFLean.Full.Contrib.UFK.BasisStatement → ∀ q : _root_.SFLean.Full.Contrib.SUPC.Job, _root_.SFLean.Full.Contrib.SUPC.ShapeRange q →
    _root_.SFLean.Full.Thermal.Energy.parametersValid (_root_.SFLean.Full.Contrib.CCAL.energyParameters q) →
    ∀ d : _root_.SFLean.Full.Thermal.Energy.ThermalData (_root_.SFLean.Full.Contrib.CCAL.energyParameters q).geometry,
      _root_.SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 (_root_.SFLean.Full.Contrib.CCAL.energyParameters q) d →
      (_root_.SFLean.Full.Thermal.Energy.equilibriumLaw (_root_.SFLean.Full.Contrib.CCAL.energyParameters q) d).map (_root_.SFLean.Full.Contrib.CCAL.configurationEquiv q.N) =
        _root_.SFLean.Full.Contrib.SUPC.equilibrium q

/-- Scalar bounded-field heat is constructed on the labelled compact smooth closure. -/
def P_Contrib_CFIX_ContainerKernelStatementV3 : Prop :=
  _root_.SFLean.Full.Contrib.CFIX.LabelledContainerJetDictionaryStatementV3 → SFLean.Full.Contrib.UFK.BasisStatement →
    ∀ U : _root_.Set _root_.SFLean.Full.Operators.R3, _root_.SFLean.Full.Thermal.Energy.geometryValid (.container (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U)) →
      ∃ h : _root_.SFLean.Full.Thermal.Energy.HeatKernelData (.container (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U)),
        _root_.SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2
          (.container (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U)) h ∧
        _root_.SFLean.Full.Thermal.Energy.KernelPositivityStatement (.container (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U)) h

/-- Projection traces are applied after the labelled heat construction. -/
def P_Contrib_CFIX_PositivePermutationStatementV3 : Prop :=
  SFLean.Full.Contrib.UFK.P_Contrib_CFIX_ContainerKernelStatementV3 → _root_.SFLean.Full.Contrib.CCAL.SymmetricTraceStatement → _root_.SFLean.Full.Contrib.CCAL.DistinguishedTraceStatement →
    _root_.SFLean.Full.Contrib.CFIX.LabelledContainerJetDictionaryStatementV3 → SFLean.Full.Contrib.UFK.BasisStatement →
      ∀ q : _root_.SFLean.Full.Contrib.SUPC.Job, _root_.SFLean.Full.Contrib.SUPC.ShapeRange q →
        _root_.SFLean.Full.Fix2.THM1.PositivePermutationStatementV2 (_root_.SFLean.Full.Contrib.CCAL.energyParameters q)

end SFLean.Full.Contrib.UFK
