module

public import SFLean.Full.Fix2.THM2.Purification
public import SFLean.Full.Fix2.THM2.Window

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Fix2.THM2
open SFLean.Full.Thermal.Slab

def endpointRate (s : Spatial) (D : ℝ) (j : Fin 6) : ℝ :=
  if j.val = 0 then D else s.theta*s.b*D^(2/3:ℝ)

/-- The common spatial witness must realize these rates; numerical ranges alone do not. -/
def spatialEndpointRates (s : Spatial) : Prop :=
  ∃ c D0 : ℝ, 0 < c ∧ 2 < D0 ∧
    ∀ (F : Family) H t depth, 0 < t → t ≤ 1 → 12 < depth → ∀ q,
      supplyPoint s F t D0 q → ∀ j : Fin 6, j.val < 3 → ∀ A : Finset Site,
      allowedSet q.geometry depth A →
      (purifiedPaths q) {x | ∀ v ∈ A, bad s q H j v x} ≤
        ENNReal.ofReal (Real.exp (-c*endpointRate s (density q) j*A.card))

def CommonSpatialSelectionStatementV2 : Prop :=
  ∃ s : Spatial, spatialRanges s ∧ regularityBudget s ∧ spatialEndpointRates s

def EndpointTestSupplyStatementV2 (s : Spatial) : Prop :=
  spatialRanges s → spatialEndpointRates s → EndpointTestSupplyStatement s

theorem endpointRate_floorV2 (s : Spatial) (hs : spatialRanges s) (c p : ℝ)
    (hc : 0 < c) (hp : 0 < p) :
    ∃ D0 : ℝ, 2 < D0 ∧ ∀ D : ℝ, D0 ≤ D → ∀ j : Fin 6,
      Real.exp (-c*endpointRate s D j) ≤ p := by
  have htheta : 0 < s.theta := hs.2.2.1
  have hb : 0 < s.b := hs.2.2.2.2.1
  have hlin : Tendsto (fun D : ℝ => Real.exp (-c*D)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).mpr tendsto_id)
  have hclose : Tendsto (fun D : ℝ => Real.exp (-(c*s.theta*s.b)*D^(2/3:ℝ)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
      (neg_neg_of_pos (by positivity : 0 < c*s.theta*s.b))).mpr
        (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)))
  obtain ⟨D1, hD1⟩ := eventually_atTop.1 ((tendsto_order.1 hlin).2 p hp)
  obtain ⟨D2, hD2⟩ := eventually_atTop.1 ((tendsto_order.1 hclose).2 p hp)
  refine ⟨max 3 (max D1 D2), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro D hD j
  have hd1 : D1 ≤ D := (le_max_left D1 D2).trans ((le_max_right _ _).trans hD)
  have hd2 : D2 ≤ D := (le_max_right D1 D2).trans ((le_max_right _ _).trans hD)
  unfold endpointRate
  split_ifs
  · exact (hD1 D hd1).le
  · convert (hD2 D hd2).le using 2; ring

theorem endpointTestSupplyV2 (s : Spatial) : EndpointTestSupplyStatementV2 s := by
  intro hs hrates p hp _hp1
  obtain ⟨c, Dr, hc, hDr, hrate⟩ := hrates
  obtain ⟨Dn, hDn, hnum⟩ := endpointRate_floorV2 s hs c p hc hp
  refine ⟨max Dr Dn, lt_of_lt_of_le hDr (le_max_left _ _), ?_⟩
  intro F H t depth ht ht1 hdepth q hq j hj A hA
  have hrq := supplyPoint_mono s F t (le_max_left Dr Dn) q hq
  have hD : Dn ≤ density q := (le_max_right Dr Dn).trans hq.2.2.2.2.2.2.1
  apply (hrate F H t depth ht ht1 hdepth q hrq j hj A hA).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (Real.exp (-c*endpointRate s (density q) j))^A.card := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ p^A.card := pow_le_pow_left₀ (Real.exp_pos _).le (hnum _ hD j) _

def ScaleSupplyStatementV2 (s : Spatial) : Prop :=
  spatialRanges s → ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ D0 : ℝ, 2 < D0 ∧
    ∀ F q, supplyPoint s F t D0 q → basicRanges q ∧ scaleRanges s q

def ReadinessSupplyStatementV2 (s : Spatial) (k : KernelConstants) (C : ℝ) : Prop :=
  spatialRanges s → kernelConstantsValid k → thermalSupplyAt s k C →
    ScaleSupplyStatementV2 s → (∀ q, SlabMassStatementV2 q) →
    (∀ q, PurifiedMarginalStatementV2 q) → ReadinessSupplyStatement s k C

theorem readinessSupplyV2 (s : Spatial) (k : KernelConstants) (C : ℝ) :
    ReadinessSupplyStatementV2 s k C := by
  intro hs _hk hthermal hscale hmass hpur t ht ht1
  obtain ⟨Dt, hDt, hth⟩ := hthermal
  obtain ⟨Ds, hDs, hsc⟩ := hscale hs t ht ht1
  let D0 := max Dt (max Ds (k.floor t))
  refine ⟨D0, lt_of_lt_of_le hDt (le_max_left _ _), ?_⟩
  intro F q hq
  have hqt := supplyPoint_mono s F t (le_max_left Dt _) q hq
  have hqs := supplyPoint_mono s F t
    ((le_max_left Ds _).trans (le_max_right Dt _)) q hq
  obtain ⟨hb, hscales⟩ := hsc F q hqs
  have htherm := hth q (supplyPoint_referenceRange s F t Dt q hqt)
  have hZ := canonicalPositivity_partition q htherm.1
  have hf : k.floor q.t ≤ density q := by
    rw [hq.2.1]
    exact ((le_max_right Ds _).trans (le_max_right Dt _)).trans hq.2.2.2.2.2.2.1
  exact ⟨hb, hscales, hf, hZ, purifiedProbabilityV2 q hb hZ (hmass q) (hpur q), htherm⟩

theorem lawTransferSupplyV2 (s : Spatial) (k : KernelConstants) (C : ℝ)
    (hready : ReadinessSupplyStatement s k C) (hpur : ∀ q, PurifiedMarginalStatementV2 q)
    (hord : ∀ q, basicRanges q → PositivePartitionStatement q → OrdinaryMarginalStatement q) :
    LawTransferSupplyStatement s := by
  intro t ht ht1
  obtain ⟨D0, hD0, h⟩ := hready t ht ht1
  refine ⟨D0, hD0, ?_⟩
  intro F q hq
  have hr := h F q hq
  exact ⟨hpur q hr.1 hr.2.2.2.1, hord q hr.1 hr.2.2.2.1⟩

theorem visitorTestSupply_assemblyV2 (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (hs : spatialRanges s) (hk : kernelConstantsValid k) (hC : 0 < C) (hC0 : 0 < C0)
    (hm : RawMomentStatement s k C C0) (hmeas : StatisticMeasurableStatement s)
    (hcount : StatisticDoubleCountStatement s) (hthermal : thermalSupplyAt s k C)
    (hscale : ScaleSupplyStatementV2 s) (hmass : ∀ q, SlabMassStatementV2 q)
    (hpur : ∀ q, PurifiedMarginalStatementV2 q)
    (hn : VisitorNumericsStatementV2 s k C C0) (heta : GaussianEtaSumStatementV2 k)
    (hrem : UniformRemainderStatementV2 s k C) : VisitorTestSupplyStatement s :=
  visitorTestSupply_assembly s k C C0 hm hmeas hcount
    (readinessSupplyV2 s k C hs hk hthermal hscale hmass hpur) (hn hs hk hC hC0 heta hrem)

theorem diameterTestSupply_assemblyV2 (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (hs : spatialRanges s) (hk : kernelConstantsValid k) (hC : 0 < C) (hC0 : 0 < C0)
    (hm : RawMomentStatement s k C C0) (hmeas : StatisticMeasurableStatement s)
    (hcount : StatisticDoubleCountStatement s) (hthermal : thermalSupplyAt s k C)
    (hscale : ScaleSupplyStatementV2 s) (hmass : ∀ q, SlabMassStatementV2 q)
    (hpur : ∀ q, PurifiedMarginalStatementV2 q)
    (hn : DiameterNumericsStatementV2 s k C C0) (heta : GaussianEtaSumStatementV2 k)
    (hrem : UniformRemainderStatementV2 s k C) : DiameterTestSupplyStatement s :=
  diameterTestSupply_assembly s k C C0 hm hmeas hcount
    (readinessSupplyV2 s k C hs hk hthermal hscale hmass hpur) (hn hs hk hC hC0 heta hrem)

theorem irregularTestSupply_assemblyV2 (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (hs : spatialRanges s) (hk : kernelConstantsValid k) (hC : 0 < C) (hC0 : 0 < C0)
    (hm : RawMomentStatement s k C C0) (hmeas : StatisticMeasurableStatement s)
    (hcount : StatisticDoubleCountStatement s) (hthermal : thermalSupplyAt s k C)
    (hscale : ScaleSupplyStatementV2 s) (hmass : ∀ q, SlabMassStatementV2 q)
    (hpur : ∀ q, PurifiedMarginalStatementV2 q)
    (hn : IrregularNumericsStatementV2 s k C C0) (heta : GaussianEtaSumStatementV2 k)
    (hrem : UniformRemainderStatementV2 s k C) : IrregularTestSupplyStatement s :=
  irregularTestSupply_assembly s k C C0 hm hmeas hcount
    (readinessSupplyV2 s k C hs hk hthermal hscale hmass hpur) (hn hs hk hC hC0 heta hrem)

end SFLean.Full.Fix2.THM2
