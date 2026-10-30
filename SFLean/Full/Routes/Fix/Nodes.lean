module

public import SFLean.Full.Routes.ConsumerBridge
public import SFLean.Full.Routes.GeneralDyadic

@[expose] public section

noncomputable section
open MeasureTheory
open scoped Classical BigOperators

namespace SFLean.Full.Routes.Fix

/-- A generic contract for the actual length-fuelled detour. -/
def DetourPathStatementV2 : Prop :=
  ∀ (B : Set Vertex) (P : List Vertex) (a b : Vertex),
    pathIn Set.univ a b P →
    (∀ z ∈ P, z ∈ B → (component 1 B z).Finite ∧
      a ∈ exterior (component 1 B z) ∧ b ∈ exterior (component 1 B z)) →
    a ∉ B → b ∉ B → pathIn Bᶜ a b (detour B P)

def windingEndpoint (K : ℕ) (ω : WindingSeed K) : Vertex :=
  ofInt fun i => intCoord (windingBase K ω 0) i + if i = 0 then (K : ℤ) else 0

/-- The remaining small-lift and fill-test interface for winding termination. -/
def WindingLiftAdmissibilityStatementV2 : Prop :=
  ∀ K, 20 ≤ K → ∀ B (ω : WindingSeed K), windingPass K B ω →
    let A := project K ⁻¹' B
    windingBase K ω 0 ∉ A ∧ windingEndpoint K ω ∉ A ∧
    ∀ z ∈ windingLift K ω, z ∈ A → (component 1 A z).Finite ∧
      windingBase K ω 0 ∈ exterior (component 1 A z) ∧
      windingEndpoint K ω ∈ exterior (component 1 A z)

def WindingDetourTerminationStatementV2 : Prop :=
  WindingLiftAdmissibilityStatementV2 → WindingLiftEndpointsStatement →
    WindingDetourTerminationStatement

def WindingCorrectedDerivationStatementV2 : Prop :=
  WindingDetourTerminationStatement → WindingLiftEndpointsStatement →
    OpenProjectionHomologyStatement → WindingCorrectedStatement

/-- The five-occurrence estimate applies to each complete anchored segment. -/
def AreaSegmentLevelCapStatementV2 : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x (ω : AreaSeed H) (b : Fin 4) (u : ℤ),
    ((areaSegment H x ω b).filter fun z => intCoord z 0 = u).length ≤ 5

/-- Every intermediate occurrence has a level between the two endpoint levels. -/
def AreaSegmentBetweenStatementV2 : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x (ω : AreaSeed H) (b : Fin 4),
    ∀ a c, a ≤ c → c < (areaSegment H x ω b).length → ∀ r, a ≤ r → r ≤ c →
      min (intCoord (atCell (areaSegment H x ω b) a) 0)
          (intCoord (atCell (areaSegment H x ω b) c) 0) ≤
        intCoord (atCell (areaSegment H x ω b) r) 0 ∧
      intCoord (atCell (areaSegment H x ω b) r) 0 ≤
        max (intCoord (atCell (areaSegment H x ω b) a) 0)
          (intCoord (atCell (areaSegment H x ω b) c) 0)

def AreaRemovedArcDerivationStatementV2 : Prop :=
  AreaSuffixInvariantStatement → ComponentSpanStatement →
    AreaSegmentLevelCapStatementV2 → AreaSegmentBetweenStatementV2 → AreaRemovedArcStatement

/-- The quantitative certificate needed at every active splice, including the final iterate. -/
def AreaSplicePathStatementV2 : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x B (ω : AreaSeed H), areaPass H x B ω →
    ∀ b : Fin 4, ∀ t ≤ (areaSegment H x ω b).length,
    let W := (spliceStep B)^[t] (areaSegment H x ω b)
    ∀ k ks, badIndices B W = k :: ks →
    let C := component 1 B (atCell W k)
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    pathIn (shell C) (atCell W (k-1)) (atCell W (j+1))
      (shellPath C (atCell W (k-1)) (atCell W (j+1))) ∧
      (shellPath C (atCell W (k-1)) (atCell W (j+1))).length ≤ 26*C.ncard

def AreaSplicePathDerivationStatementV2 : Prop :=
  ShellPathStatement → AreaSuffixInvariantStatement → AreaSplicePathStatementV2

/-- Total error before applying the squared-size budget or nominal estimates. -/
def AreaCorrectedCostStatementV2 : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x B (ω : AreaSeed H), areaPass H x B ω →
    (areaCorrected H x B ω).length ≤ (polygon H x ω).length +
      104 * ∑ C ∈ metComponents B (polygon H x ω), C.ncard^2 ∧
    |area (areaCorrected H x B ω) - area (polygon H x ω)| ≤
      256 * (∑ C ∈ metComponents B (polygon H x ω), (C.ncard^2 : ℕ) : ℕ)

def AreaCostDerivationStatementV2 : Prop :=
  AreaDetourTerminationStatement → AreaSplicePathStatementV2 → AreaSingleSpliceStatement →
    AreaCorrectedCostStatementV2

def AreaAccumulationStatementV2 : Prop :=
  AreaClosureStatement → AreaNominalAreaStatement → AreaCorrectedCostStatementV2 →
    AreaCorrectedLengthStatement ∧ AreaCorrectedAreaStatement

def GeneralDyadicDensityDerivationStatementV2 : Prop :=
  GeneralDyadicDominationStatement → ConditionalDensityFromDominationStatement →
    GeneralDyadicDensityStatement

def WindingConditionalStepDerivationStatementV2 : Prop :=
  GeneralDyadicPeriodicStatement → WindingPointwiseTestsStatement → SoftTestSummationStatement →
    WindingConditionalStepStatement

def LargeAreaCycleDerivationStatementV2 : Prop :=
  AreaIsoperimetricStatement → CycleFunctionalsStatement → CycleStepPartitionStatement →
    LargeAreaCycleStatement

def PeriodicIndependentPastDerivationStatementV2 : Prop :=
  DyadicPeriodicStatement → PeriodicIndependentPastStatement

def FiniteRejectionDerivationStatementV2 : Prop :=
  SeedLawsStatement → AllFieldRouterMeasurableStatement → SeedwiseRejectionStatement →
    FiniteRejectionStatement

def ComponentSecondMomentDerivationStatementV2 : Prop :=
  AnimalTailStatement → ComponentSecondMomentStatement

def AreaRejectionTailsDerivationStatementV2 : Prop :=
  AnimalTailStatement → ShellBoundsStatement → ComponentSpanStatement → BallCountStatement →
    AreaClosureStatement → AreaBudgetTailStatement ∧ AnchorTailStatement

end SFLean.Full.Routes.Fix
