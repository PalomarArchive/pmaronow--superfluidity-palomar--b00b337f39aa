module

public import SFLean.Full.Fix2.LTOR.Parameters
public import SFLean.Full.Fix2.LTOR.Events
public import SFLean.Full.Torus.Targets
public import SFLean.Full.Fix2.LTOR.Spatial
public import SFLean.Full.Fix2.LTOR.SurgeryBridge

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.Fix2.LTOR
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def HeadlineConclusionV2 (sc : SFLean.Skeleton.Spatial) : Prop :=
  ∃ c₀ > 0, ∃ c₁ > 0,
    2*c₀ < sc.α0^3 ∧ UniformHolds sc.α0 c₀ c₁ ∧ EventualHolds sc.α0 c₀ c₁ ∧
    MainHolds sc.α0 c₀ c₁ ∧ LowerCovarianceHolds sc.α0 c₀ c₁

def HeadlineStatementV2 (sc : SFLean.Skeleton.Spatial) : Prop :=
  SpatialLocalConditionsV2 sc → TorusSupplyStatementV2 sc → HeadlineConclusionV2 sc

def ScaledTheoremStatementV2 : Prop :=
  ∀ c, PreparedV2 c → ∀ p, ScaledInput c p → ScaledConclusion c p

end SFLean.Full.Fix2.LTOR
