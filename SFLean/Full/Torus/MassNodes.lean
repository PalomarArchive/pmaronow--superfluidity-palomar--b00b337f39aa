module

public import SFLean.Full.Torus.Exposure
public import SFLean.Full.Defs.Paths.BridgeNodes
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Range, local charts, half factorization and crossed masses, P:3509–3650. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

def ValidTables (p : SlabParams) (E : Exposed p) : Prop :=
  (∀ v, (E.2.2.1 v).entries.Nodup ∧
    ((E.2.2.1 v).entries.length = p.m*p.M ∨ (E.2.2.1 v).entries = [])) ∧
  (∀ v w, v ≠ w → Disjoint (E.2.2.1 v).entries.toFinset (E.2.2.1 w).entries.toFinset) ∧
  (∀ i ∈ rows p E, inCell p (anchor p E i) (E.1.1 i))
def TableValidityStatement : Prop :=
  ∀ p, standing p → ∀ E, attained p E → ValidTables p E ∧ separated p E
def HalfRangeStatement : Prop :=
  ∀ p y z ω, halfMinus p y ω → halfPlus p z ω →
    ‖lift p ω oneTime-lift p ω zeroTime‖ ≤ 40 ∧
    ∀ s : Time, ‖lift p ω s-lift p ω zeroTime‖ ≤ 60

theorem half_range : HalfRangeStatement := by
  intro p y z ω hm hp
  let mid : Time := ⟨1/2,by norm_num,by norm_num⟩
  have hleft := hm.2.1 mid (by norm_num [mid])
  have hright := hp.2.1 mid (by norm_num [mid])
  have hend : ‖lift p ω oneTime-lift p ω zeroTime‖ ≤ 40 := by
    have htriangle := norm_add_le (lift p ω oneTime-lift p ω mid) (lift p ω mid-lift p ω zeroTime)
    rw [sub_add_sub_cancel] at htriangle
    rw [norm_sub_rev (lift p ω oneTime) (lift p ω mid)] at htriangle
    linarith
  refine ⟨hend,?_⟩
  intro s
  by_cases hs : s.val ≤ 1/2
  · exact (hm.2.1 s hs).trans (by norm_num)
  · have hh := hp.2.1 s (le_of_not_ge hs)
    have htriangle := norm_add_le (lift p ω s-lift p ω oneTime) (lift p ω oneTime-lift p ω zeroTime)
    rw [sub_add_sub_cancel] at htriangle
    linarith

def HalfDependenceStatement : Prop :=
  ∀ p, standing p →
    (∀ y ω η, (∀ s : Time, s.val ≤ 1/2 → ω s = η s) →
      (halfMinus p y ω ↔ halfMinus p y η)) ∧
    (∀ z ω η, (∀ s : Time, 1/2 ≤ s.val → ω s = η s) →
      (halfPlus p z ω ↔ halfPlus p z η))
def RegularToHalfStatement : Prop :=
  ∀ p, standing p → ∀ v ω, regular p ω →
    (∃ z : C(Time,R3), isLift (side p) ω z ∧ ∀ s, ‖z s-cellCenter p v‖ ≤ 10) →
    halfMinus p (ω zeroTime) ω ∧ halfPlus p (ω oneTime) ω
def LocalChartStatement : Prop :=
  ∀ p, standing p → ∀ v : Cell p,
    Set.InjOn (project (side p)) (Metric.closedBall (cellCenter p v) 400) ∧
    ∀ x ∈ Metric.closedBall (cellCenter p v) 400, ∀ y ∈ Metric.closedBall (cellCenter p v) 400,
      torusDistance (side p) (project (side p) x) (project (side p) y) = ‖x-y‖
def RangeStatement : Prop :=
  HalfRangeStatement → LocalChartStatement →
  ∀ p, standing p → ∀ E, ValidTables p E →
    ∀ i ∈ rows p E, ∀ j ∈ slots p E, ∀ ω ∈ permitted p E i j,
      ∀ s : Time, torusDistance (side p) (ω s)
        (project (side p) (cellCenter p (anchor p E i))) ≤ 61
def DistantAvoidanceStatement : Prop :=
  RangeStatement → HalfRangeStatement → LocalChartStatement →
  ∀ p, standing p → ∀ E, ValidTables p E →
    ∀ i ∈ rows p E, ∀ k ∈ rows p E, 123 < cellDist p (anchor p E i) (anchor p E k) →
    ∀ j ∈ slots p E, ∀ l ∈ slots p E,
    ∀ ω ∈ permitted p E i j, ∀ η ∈ permitted p E k l, ∀ s : Time,
      r p < torusDistance (side p) (ω s) (η s)
def NearbyRowsStatement : Prop :=
  ∀ p, standing p → ∀ E, ValidTables p E → ∀ i ∈ rows p E,
    ((rows p E).filter (fun k => cellDist p (anchor p E i) (anchor p E k) ≤ 123)).card ≤
      247^3*p.m*p.M
def SurvivalFactorizationBridgeStatement : Prop :=
  RangeStatement → DistantAvoidanceStatement → HalfRangeStatement → LocalChartStatement →
    SurvivalFactorizationStatement
def HalfProbabilitiesBorelStatement : Prop :=
  HalfEventsBorelStatement → EuclideanKernelMeasurableStatement →
  ∀ p, standing p → ∀ i j,
    Measurable (fun z : Exposed p × R3 => pMinus p z.1 i z.2) ∧
    Measurable (fun z : Exposed p × R3 => pPlus p z.1 j z.2)
def HalfProbabilitiesRangeStatement : Prop :=
  ∀ p, standing p → ∀ E i j u, pMinus p E i u ≤ 1 ∧ pPlus p E j u ≤ 1
def AccessBorelStatement : Prop :=
  HalfProbabilitiesBorelStatement → HalfEventsBorelStatement → EuclideanKernelMeasurableStatement →
  ∀ p, standing p → (∀ i j, MeasurableSet {E | accessible p E i j}) ∧
    (∀ mst a (F : Finset (Cell p)), MeasurableSet {z | F ⊆ vulnerable p mst a z})
def midpointMass (p : SlabParams) (E : Exposed p) (i l : Row p) : ℝ≥0∞ :=
  ∫⁻ u in Metric.closedBall (cellCenter p (anchor p E i)) 400,
    ENNReal.ofReal (heatDensity p.t
      (u-nearestLift p (cellCenter p (anchor p E i)) (E.1.1 i))) *
    ENNReal.ofReal (heatDensity p.t (nearestLift p u (E.1.2 l)-u)) *
    pMinus p E i u * pPlus p E l u ∂euclideanLebesgue
def MidpointFactorizationStatement : Prop :=
  EuclideanBridgeSplitStatement → HalfDependenceStatement → LocalChartStatement →
  ∀ p, standing p → ∀ E, ValidTables p E → ∀ i ∈ rows p E, ∀ l ∈ slots p E,
    rowKernel p E i l univ = midpointMass p E i l
def CrossSuccessIntersectionStatement : Prop :=
  HalfProbabilitiesRangeStatement → HalfProbabilitiesBorelStatement →
  HalfEventsBorelStatement → EuclideanKernelMeasurableStatement →
  ∀ p, standing p → ∀ E, ValidTables p E → ∀ i ∈ rows p E, ∀ k ∈ rows p E,
    anchor p E i = anchor p E k ∨ face p (anchor p E i) (anchor p E k) →
    ∀ j ∈ slots p E, ∀ l ∈ slots p E, accessible p E i j → accessible p E k l →
      ENNReal.ofReal (0.98 : ℝ) ≤
        (euclideanLebesgue.restrict (cellBox p (anchor p E k)))
          {u | ENNReal.ofReal (0.9 : ℝ) ≤ pMinus p E i u ∧
               ENNReal.ofReal (0.9 : ℝ) ≤ pPlus p E l u}
def CrossedMidpointLowerStatement : Prop :=
  CrossSuccessIntersectionStatement → HalfProbabilitiesRangeStatement →
  HalfProbabilitiesBorelStatement → HalfEventsBorelStatement → EuclideanKernelMeasurableStatement →
  ∀ p, standing p → ∀ E, ValidTables p E → ∀ i ∈ rows p E, ∀ k ∈ rows p E,
    anchor p E i = anchor p E k ∨ face p (anchor p E i) (anchor p E k) →
    ∀ j ∈ slots p E, ∀ l ∈ slots p E, accessible p E i j → accessible p E k l →
      ENNReal.ofReal (zminus p) ≤ midpointMass p E i l
def UniversalMassUpperStatement : Prop :=
  LocalChartStatement → HalfRangeStatement →
  ∀ p, standing p → ∀ E, ValidTables p E → ∀ i ∈ rows p E, ∀ j ∈ slots p E,
    rowKernel p E i j univ ≤ ENNReal.ofReal (zplus p)
def MassBoundsStatement : Prop :=
  ∀ p, standing p → ∀ E, ValidTables p E →
    (∀ i ∈ rows p E, ∀ j ∈ slots p E,
      rowKernel p E i j univ ≤ ENNReal.ofReal (zplus p)) ∧
    (∀ i ∈ rows p E, ∀ k ∈ rows p E,
      anchor p E i = anchor p E k ∨ face p (anchor p E i) (anchor p E k) →
      ∀ j ∈ slots p E, ∀ l ∈ slots p E, accessible p E i j → accessible p E k l →
        ENNReal.ofReal (zminus p) ≤ rowKernel p E i l univ)

theorem assemble_mass_bounds (hsplit : EuclideanBridgeSplitStatement)
    (hkernel : EuclideanKernelMeasurableStatement) (hb : HalfEventsBorelStatement)
    (hd : HalfDependenceStatement) (hc : LocalChartStatement)
    (hp : HalfProbabilitiesRangeStatement) (hmeas : HalfProbabilitiesBorelStatement)
    (hi : CrossSuccessIntersectionStatement) (hl : CrossedMidpointLowerStatement)
    (hm : MidpointFactorizationStatement) (hu : UniversalMassUpperStatement) :
    MassBoundsStatement := by
  intro p hs E he
  refine ⟨hu hc half_range p hs E he,?_⟩
  intro i hi' k hk hneigh j hj l hl' ha ha'
  rw [hm hsplit hd hc p hs E he i hi' l hl']
  exact hl hi hp hmeas hb hkernel p hs E he i hi' k hk hneigh j hj l hl' ha ha'

end SFLean.Full.Torus
