module

public import SFLean.Full.Thermal.Slab.Supply

@[expose] public section

/-! The three trajectory tests from the raw moment and explicit scalar payments. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Thermal.Slab

inductive Trajectory where
  | visitors
  | irregular
  | diameter
def testIndex : Trajectory → Fin 6
  | .visitors => 3
  | .irregular => 4
  | .diameter => 5
def testEvent : Trajectory → Event
  | .visitors => .all
  | .irregular => .irregular
  | .diameter => .diameter
def testThreshold (s : Spatial) (q : Parameters) (H : ℝ) : Trajectory → ℝ
  | .visitors => H*density q
  | .irregular => 1
  | .diameter => s.theta*density q
def StatisticMeasurableStatement (s : Spatial) : Prop :=
  ∀ q E A, Measurable (markedStatistic s q E A)
def StatisticDoubleCountStatement (s : Spatial) : Prop :=
  ∀ q A H (j : Trajectory) x, (∀ v ∈ A, bad s q H (testIndex j) v x) →
    testThreshold s q H j*A.card ≤ markedStatistic s q (testEvent j) A x
def Ready (s : Spatial) (k : KernelConstants) (C : ℝ) (q : Parameters) : Prop :=
  basicRanges q ∧ scaleRanges s q ∧ k.floor q.t ≤ density q ∧
    PositivePartitionStatement q ∧ IsProbabilityMeasure (purifiedPaths q) ∧
    ThermalInputsStatement s k C q
def ReadinessSupplyStatement (s : Spatial) (k : KernelConstants) (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ D0 : ℝ, 2 < D0 ∧
    ∀ F q, supplyPoint s F t D0 q → Ready s k C q
def visitorTilt (c t : ℝ) : ℝ := c*t
def irregularTilt (p : ℝ) : ℝ := Real.log (2/p)
def testPayment (s : Spatial) (k : KernelConstants) (q : Parameters)
    (H p C C0 lam : ℝ) (j : Trajectory) : Prop :=
  0 < lam ∧ smallness k q (testEvent j) lam C0 ∧
  C*density q*weightedEta k q (testEvent j) lam + remainder k q C -
    lam*testThreshold s q H j ≤ Real.log p

def VisitorNumericsStatement (s : Spatial) (k : KernelConstants) (C C0 : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ c H : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < H ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ D0 : ℝ, 2 < D0 ∧
    ∀ F q, supplyPoint s F t D0 q →
      testPayment s k q H p C C0 (visitorTilt c t) .visitors
def DiameterNumericsStatement (s : Spatial) (k : KernelConstants) (C C0 : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ tb : ℝ, tb ∈ Ioc 0 1 ∧
    ∀ t ∈ Ioc 0 tb, ∃ D0 : ℝ, 2 < D0 ∧ ∀ F H q,
    supplyPoint s F t D0 q → testPayment s k q H p C C0 1 .diameter
def IrregularNumericsStatement (s : Spatial) (k : KernelConstants) (C C0 : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∃ D0 : ℝ, 2 < D0 ∧ ∀ F H q, supplyPoint s F t D0 q →
      testPayment s k q H p C C0 (irregularTilt p) .irregular

theorem allowedSet_latticeSet (q : Parameters) (depth : ℝ) (A : Finset Site)
    (h : allowedSet q.geometry depth A) : latticeSet q.geometry A := by
  cases hg : q.geometry with
  | torus L => simpa [allowedSet, siteAllowed, latticeSet, hg] using h
  | container U => trivial

theorem test_from_moment (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (hmoment : RawMomentStatement s k C C0) (hmeas : StatisticMeasurableStatement s)
    (hcount : StatisticDoubleCountStatement s) (q : Parameters) (H p depth lam : ℝ)
    (j : Trajectory) (hp : 0 < p) (hq : Ready s k C q) (ha : alphaWindow s q)
    (hpay : testPayment s k q H p C C0 lam j) :
    singleTestBound s q H p depth (purifiedPaths q) (testIndex j) := by
  classical
  let : IsProbabilityMeasure (purifiedPaths q) := hq.2.2.2.2.1
  intro A hA
  by_cases hne : A.Nonempty
  · have hM := hmoment q (testEvent j) lam A hq.1 ha hq.2.1 hq.2.2.1 hne
      (allowedSet_latticeSet q depth A hA) hpay.1 hq.2.2.2.1 hq.2.2.2.2.2 hpay.2.1
    have hMarkov := exponentialMarkov (Path q.N) (purifiedPaths q)
      (markedStatistic s q (testEvent j) A) (hmeas q (testEvent j) A)
      {x | ∀ v ∈ A, bad s q H (testIndex j) v x} lam
      (testThreshold s q H j*A.card) (momentCost k q (testEvent j) lam C A)
      (fun x hx => mul_nonneg hpay.1.le (sub_nonneg.mpr (hcount q A H j x hx))) hM
    refine hMarkov.trans ?_
    have hcost : momentCost k q (testEvent j) lam C A-lam*(testThreshold s q H j*A.card) ≤
        Real.log p*A.card := by
      have h := mul_le_mul_of_nonneg_right hpay.2.2 (Nat.cast_nonneg A.card)
      dsimp [momentCost]
      nlinarith
    calc
      _ ≤ ENNReal.ofReal (Real.exp (Real.log p*A.card)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hcost)
      _ = _ := by rw [mul_comm (Real.log p), Real.exp_nat_mul, Real.exp_log hp]
  · have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty]

theorem visitorTestSupply_assembly (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (hm : RawMomentStatement s k C C0) (hmeas : StatisticMeasurableStatement s)
    (hcount : StatisticDoubleCountStatement s) (hr : ReadinessSupplyStatement s k C)
    (hn : VisitorNumericsStatement s k C C0) : VisitorTestSupplyStatement s := by
  intro p hp hp1
  obtain ⟨c, H, hc, hc1, hH, hnums⟩ := hn p hp hp1
  refine ⟨H, hH, ?_⟩
  intro t ht ht1
  obtain ⟨Dn, hDn, hnum⟩ := hnums t ht ht1
  obtain ⟨Dr, hDr, hready⟩ := hr t ht ht1
  refine ⟨Dn+Dr, by linarith, ?_⟩
  intro F depth hdepth q hq
  have hnq := supplyPoint_mono s F t (by linarith : Dn ≤ Dn+Dr) q hq
  have hrq := supplyPoint_mono s F t (by linarith : Dr ≤ Dn+Dr) q hq
  exact test_from_moment s k C C0 hm hmeas hcount q H p depth (visitorTilt c t)
    .visitors hp (hready F q hrq) hq.2.2.2.1 (hnum F q hnq)

theorem diameterTestSupply_assembly (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (hm : RawMomentStatement s k C C0) (hmeas : StatisticMeasurableStatement s)
    (hcount : StatisticDoubleCountStatement s) (hr : ReadinessSupplyStatement s k C)
    (hn : DiameterNumericsStatement s k C C0) : DiameterTestSupplyStatement s := by
  intro p hp hp1
  obtain ⟨tb, htb, hnums⟩ := hn p hp hp1
  refine ⟨tb, htb, ?_⟩
  intro t ht
  obtain ⟨Dn, hDn, hnum⟩ := hnums t ht
  obtain ⟨Dr, hDr, hready⟩ := hr t ht.1 (ht.2.trans htb.2)
  refine ⟨Dn+Dr, by linarith, ?_⟩
  intro F H depth hdepth q hq
  have hnq := supplyPoint_mono s F t (by linarith : Dn ≤ Dn+Dr) q hq
  have hrq := supplyPoint_mono s F t (by linarith : Dr ≤ Dn+Dr) q hq
  exact test_from_moment s k C C0 hm hmeas hcount q H p depth 1
    .diameter hp (hready F q hrq) hq.2.2.2.1 (hnum F H q hnq)

theorem irregularTestSupply_assembly (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (hm : RawMomentStatement s k C C0) (hmeas : StatisticMeasurableStatement s)
    (hcount : StatisticDoubleCountStatement s) (hr : ReadinessSupplyStatement s k C)
    (hn : IrregularNumericsStatement s k C C0) : IrregularTestSupplyStatement s := by
  intro p hp hp1 t ht ht1
  obtain ⟨Dn, hDn, hnum⟩ := hn p hp hp1 t ht ht1
  obtain ⟨Dr, hDr, hready⟩ := hr t ht ht1
  refine ⟨Dn+Dr, by linarith, ?_⟩
  intro F H depth hdepth q hq
  have hnq := supplyPoint_mono s F t (by linarith : Dn ≤ Dn+Dr) q hq
  have hrq := supplyPoint_mono s F t (by linarith : Dr ≤ Dn+Dr) q hq
  exact test_from_moment s k C C0 hm hmeas hcount q H p depth (irregularTilt p)
    .irregular hp (hready F q hrq) hq.2.2.2.1 (hnum F H q hnq)

theorem thermalSlab_assembly (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (hkernel : MarkedKernelStatement s k) (hcolor : ColoredComparisonStatement s k)
    (htrace : ColoredPartitionEstimateStatement s k C C0)
    (hlimit : MomentTruncationStatement s) (hmeas : StatisticMeasurableStatement s)
    (hcount : StatisticDoubleCountStatement s) (hr : ReadinessSupplyStatement s k C)
    (he : EndpointTestSupplyStatement s) (hl : LawTransferSupplyStatement s)
    (hv : VisitorNumericsStatement s k C C0) (hd : DiameterNumericsStatement s k C C0)
    (hi : IrregularNumericsStatement s k C C0) :
    BothSupplyStatement s ∧ TorusJointSupply s ∧ ContainerJointSupply s := by
  have hm := rawMoment_assembly s k C C0 hkernel hcolor htrace hlimit
  have hb := bothSupply_assembly s he
    (visitorTestSupply_assembly s k C C0 hm hmeas hcount hr hv)
    (diameterTestSupply_assembly s k C C0 hm hmeas hcount hr hd)
    (irregularTestSupply_assembly s k C C0 hm hmeas hcount hr hi) hl
  exact ⟨hb, torusJointSupply s hb, containerJointSupply s hb⟩

end SFLean.Full.Thermal.Slab
