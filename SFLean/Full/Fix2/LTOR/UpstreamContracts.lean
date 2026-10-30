module

public import SFLean.Full.Fix2.LTOR.ThermalDictionary
public import SFLean.Full.Fix2.LTOR.Targets
public import SFLean.Full.Fix2.LTOR.SurgeryBridge
public import SFLean.Full.Fix2.LTOR.SamplingNodes
public import SFLean.Full.Fix2.LTOR.Events
public import SFLean.Full.Torus.UpstreamContracts
public import SFLean.Full.Fix2.LTOR.Spatial
public import SFLean.Full.Fix2.LTOR.Assembly

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.Fix2.LTOR
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def SpecSupplyBridgeStatementV2 : Prop :=
  SpecCertificateAgreementStatement → SpecSlabMarginalStatement →
    ∀ s, SFLean.Full.Challenge.Stiffness.NumericalLocalConditions s →
      SFLean.Full.Challenge.Stiffness.TorusJointSupply s → TorusSupplyStatementV2 (spatialFromSpec s)

theorem spec_supply_bridge_v2 (hraw : SpecSupplyBridgeStatement) :
    SpecSupplyBridgeStatementV2 := by
  intro hevents hmarginal s hn hs
  exact ⟨spec_local_conditions_v2 s hn,hraw hevents hmarginal s hn hs⟩

def SurgeryAdapterFromFamilyStatementV2 : Prop :=
  FamilySurgeryTargets → AdapterConstructionStatementV2

theorem assemble_public_challenge_v2
    (hlocal : ∀ s, SFLean.Full.Challenge.Stiffness.NumericalLocalConditions s →
      HeadlineStatementV2 (spatialFromSpec s))
    (hevents : SpecCertificateAgreementStatement) (hmarginal : SpecSlabMarginalStatement)
    (hsupply : SpecSupplyBridgeStatementV2)
    (hwind : SFLean.Full.Winding.ThmIdSubgaussianStatement)
    (htails : SFLean.Full.Winding.CorIdTailsStatement)
    (hweak : WeakVarianceTransferConclusion) (hmeaning : PublicMeaning)
    (hasym : PublicAsymptoticBridgeStatement) (huniform : PublicUniformBridgeStatement)
    (hcov : PublicCovarianceBridgeStatement) (hupper : PublicUpperBridgeStatement) :
    SFLean.Full.Challenge.Stiffness.StiffnessChallengeStatement := by
  intro s hn hs
  have hsup := hsupply hevents hmarginal s hn hs
  obtain ⟨c₀,hc₀,c₁,hc₁,hgap,hu,he,hm,hl⟩ := hlocal s hn hsup.1 hsup
  exact ⟨c₀,c₁,hc₀,hc₁,hgap,hasym hmeaning _ _ _ he hm,huniform hmeaning _ _ _ hu,
    (hupper hwind htails).1,(hupper hwind htails).2,hcov hwind hweak _ _ _ he hl⟩

end SFLean.Full.Fix2.LTOR
