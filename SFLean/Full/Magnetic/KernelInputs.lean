module

public import SFLean.Full.Magnetic.KernelNodes
public import SFLean.Full.Defs.Paths.SplitNodes

@[expose] public section

/-! Second split of N16/N17, retaining the frozen bridge interfaces explicitly. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

def N16BridgeKernelMeasurableStatement : Prop := Paths.EuclideanKernelMeasurableStatement
def N16BridgeEndpointStatement : Prop := Paths.EuclideanEndpointStatement
def N17BridgeSplittingStatement : Prop := Paths.EuclideanBridgeSplitStatement

def N16KernelMeasurabilityStatement : Prop :=
  N16BridgeKernelMeasurableStatement → N1BorelStatement → R01CellStatement →
  ∀ p, Valid p → ∀ β : Duration, Measurable (fun z : State p × State p => kernel p β z.1 z.2)

def N16KernelDominationStatement : Prop :=
  N16BridgeEndpointStatement → N1BorelStatement → R01CellStatement →
  ∀ p, Valid p → ∀ (β : Duration) X Y, X ∈ p.domain → Y ∈ p.domain →
    Integrable (bridgeMultiplier p β) (Paths.euclideanBridge p.N β
      (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y)) ∧
    ‖kernel p β X Y‖ ≤ Real.exp (β.val*p.bound) *
      Real.rpow (4*Real.pi*β.val) (-(3*(p.N : ℝ))/2)

def N16BridgeConditioningStatement : Prop :=
  R02NamedLawsStatement → R05ContinuousKillingStatement → R01CellStatement →
  ∀ p, Valid p → ∀ t : Duration,
    (freeLaw p t.val).restrict (survival p) =
      ((Operators.torusLaw p.N p.M).restrict p.domain).bind (fun X =>
        ((Operators.torusLaw p.N p.M).restrict p.domain).bind (fun Y =>
          ((Paths.euclideanBridge p.N t (Paths.representative p.N p.M X)
            (Paths.representative p.N p.M Y)).map (Paths.projectedPath p.N p.M)).restrict (survival p)))

def N16DisintegrationFromConditioningStatement : Prop :=
  N16BridgeConditioningStatement → N16KernelBoundStatement → N1BorelStatement → R01CellStatement →
  N16DisintegrationStatement

def N17ConvolutionFromBridgeStatement : Prop :=
  N17BridgeSplittingStatement → N17BridgeConvolutionStatement

theorem assemble_kernelBound (hmeas : N16KernelMeasurabilityStatement)
    (hdom : N16KernelDominationStatement) (hbridge : N16BridgeKernelMeasurableStatement)
    (hend : N16BridgeEndpointStatement) : N16KernelBoundStatement := by
  intro h1 hcell p hp β
  exact ⟨hmeas hbridge h1 hcell p hp β, hdom hend h1 hcell p hp β⟩

theorem bridgeSplitFromFrozenNodes (hproj : Paths.BridgeProjectionStatement)
    (hext : Paths.SplitMeasureExtStatement) (hfinite : Paths.SplitBridgeFiniteStatement)
    (hfd : Paths.SplitFiniteDimensionalStatement) : N17BridgeSplittingStatement :=
  Paths.assemble_euclidean_split hproj hext hfinite hfd

end SFLean.Full.Magnetic
