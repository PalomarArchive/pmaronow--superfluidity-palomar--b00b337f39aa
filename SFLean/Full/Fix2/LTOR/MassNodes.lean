module

public import SFLean.Full.Fix2.LTOR.Events
public import SFLean.Full.Torus.MassNodes
public import SFLean.Full.Fix2.LTOR.Spatial

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.Fix2.LTOR
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def HalfProbabilitiesBorelStatementV2 : Prop :=
  HalfEventsBorelStatement → EuclideanKernelMeasurableStatement →
  ∀ p, standing p → ∀ i j,
    Measurable (fun z : Exposed p × R3 => pMinusV2 p z.1 i z.2) ∧
    Measurable (fun z : Exposed p × R3 => pPlusV2 p z.1 j z.2)

def HalfProbabilitiesRangeStatementV2 : Prop :=
  ∀ p, standing p → ∀ E i j u, pMinusV2 p E i u ≤ 1 ∧ pPlusV2 p E j u ≤ 1

def AccessBorelStatementV2 : Prop :=
  HalfProbabilitiesBorelStatementV2 → HalfEventsBorelStatement → EuclideanKernelMeasurableStatement →
  ∀ p, standing p → (∀ i j, MeasurableSet {E | accessibleV2 p E i j}) ∧
    (∀ mst a (F : Finset (Cell p)), MeasurableSet {z | F ⊆ vulnerableV2 p mst a z})

def midpointMassV2 (p : SlabParams) (E : Exposed p) (i l : Row p) : ℝ≥0∞ :=
  ∫⁻ u in Metric.closedBall (cellCenter p (anchor p E i)) 400,
    ENNReal.ofReal (heatDensity p.t
      (u-nearestLift p (cellCenter p (anchor p E i)) (E.1.1 i))) *
    ENNReal.ofReal (heatDensity p.t (nearestLift p u (E.1.2 l)-u)) *
    pMinusV2 p E i u * pPlusV2 p E l u ∂euclideanLebesgue

def MidpointFactorizationStatementV2 : Prop :=
  EuclideanBridgeSplitStatement → HalfDependenceStatement → LocalChartStatement →
  ∀ p, standing p → ∀ E, ValidTables p E → ∀ i ∈ rows p E, ∀ l ∈ slots p E,
    rowKernel p E i l univ = midpointMassV2 p E i l

def CrossSuccessIntersectionStatementV2 : Prop :=
  HalfProbabilitiesRangeStatementV2 → HalfProbabilitiesBorelStatementV2 →
  HalfEventsBorelStatement → EuclideanKernelMeasurableStatement →
  ∀ p, standing p → ∀ E, ValidTables p E → ∀ i ∈ rows p E, ∀ k ∈ rows p E,
    anchor p E i = anchor p E k ∨ face p (anchor p E i) (anchor p E k) →
    ∀ j ∈ slots p E, ∀ l ∈ slots p E, accessibleV2 p E i j → accessibleV2 p E k l →
      ENNReal.ofReal (0.98 : ℝ) ≤
        (euclideanLebesgue.restrict (targetBoxV2 p (anchor p E i) (anchor p E k)))
          {u | ENNReal.ofReal (0.9 : ℝ) ≤ pMinusV2 p E i u ∧
               ENNReal.ofReal (0.9 : ℝ) ≤ pPlusV2 p E l u}

def CrossedMidpointLowerStatementV2 : Prop :=
  CrossSuccessIntersectionStatementV2 → HalfProbabilitiesRangeStatementV2 →
  HalfProbabilitiesBorelStatementV2 → HalfEventsBorelStatement → EuclideanKernelMeasurableStatement →
  ∀ p, standing p → ∀ E, ValidTables p E → ∀ i ∈ rows p E, ∀ k ∈ rows p E,
    anchor p E i = anchor p E k ∨ face p (anchor p E i) (anchor p E k) →
    ∀ j ∈ slots p E, ∀ l ∈ slots p E, accessibleV2 p E i j → accessibleV2 p E k l →
      ENNReal.ofReal (zminus p) ≤ midpointMassV2 p E i l

def MassBoundsStatementV2 : Prop :=
  ∀ p, standing p → ∀ E, ValidTables p E →
    (∀ i ∈ rows p E, ∀ j ∈ slots p E,
      rowKernel p E i j univ ≤ ENNReal.ofReal (zplus p)) ∧
    (∀ i ∈ rows p E, ∀ k ∈ rows p E,
      anchor p E i = anchor p E k ∨ face p (anchor p E i) (anchor p E k) →
      ∀ j ∈ slots p E, ∀ l ∈ slots p E, accessibleV2 p E i j → accessibleV2 p E k l →
        ENNReal.ofReal (zminus p) ≤ rowKernel p E i l univ)

theorem assemble_mass_bounds_v2 (hsplit : EuclideanBridgeSplitStatement)
    (hkernel : EuclideanKernelMeasurableStatement) (hb : HalfEventsBorelStatement)
    (hd : HalfDependenceStatement) (hc : LocalChartStatement)
    (hp : HalfProbabilitiesRangeStatementV2) (hmeas : HalfProbabilitiesBorelStatementV2)
    (hi : CrossSuccessIntersectionStatementV2) (hl : CrossedMidpointLowerStatementV2)
    (hm : MidpointFactorizationStatementV2) (hu : UniversalMassUpperStatement) :
    MassBoundsStatementV2 := by
  intro p hs E he
  refine ⟨hu hc half_range p hs E he,?_⟩
  intro i hi' k hk hneigh j hj l hl' ha ha'
  rw [hm hsplit hd hc p hs E he i hi' l hl']
  exact hl hi hp hmeas hb hkernel p hs E he i hi' k hk hneigh j hj l hl' ha ha'

end SFLean.Full.Fix2.LTOR
