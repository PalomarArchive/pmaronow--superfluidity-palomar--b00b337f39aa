module

public import SFLean.Full.Thermal.Slab.FreeSplits
public import SFLean.Full.Thermal.Slab.PurificationExtras
public import SFLean.Full.Thermal.Slab.TraceSplits
public import SFLean.Full.Thermal.Slab.Window
public import SFLean.Full.Thermal.Slab.Correspondence
public import SFLean.Full.Thermal.Slab.Counting
public import SFLean.Full.Thermal.Slab.MarkovNodes

@[expose] public section

/-! Conditional slab assembly from the named explicit input propositions. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Thermal.Slab

def ChallengeSuppliesStatement (s : Spatial) : Prop :=
  TorusPathJointSupply s ∧ ContainerJointSupply s

theorem slabBlueprint_assembly (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (hs : spatialRanges s) (hk : kernelConstantsValid k) (hC : 0 < C) (hC0 : 0 < C0)
    (hweight : MarkWeightSupplyStatement s k) (hlocal : LocalizedKernelSupplyStatement s k)
    (hcolor : ColoredComparisonStatement s k) (hratio : ColoredRatioStatement s k C C0)
    (hlimit : MomentTruncationStatement s) (hmeas : StatisticMeasurableStatement s)
    (hready : ReadinessSupplyStatement s k C) (hend : EndpointTestSupplyStatement s)
    (hlaw : LawTransferSupplyStatement s) (heta : GaussianEtaSumStatement k)
    (hrem : UniformRemainderStatement s k C)
    (hv : VisitorNumericsFromSeriesStatement s k C C0)
    (hd : DiameterNumericsFromSeriesStatement s k C C0)
    (hi : IrregularNumericsFromSeriesStatement s k C C0)
    (hlift : CertificateLiftInvariantStatement s)
    (hprojected : ProjectedCertificateMeasurableStatement s) :
    BothSupplyStatement s ∧ ChallengeSuppliesStatement s := by
  have hkernel := markedKernel_from_supplies s k hk.1 hweight hlocal
  have htrace := coloredPartitionEstimate_assembly s k C C0 hratio (by
    intro q E lam A hq
    rcases hq with ⟨hg, hN, hV, hD, ha, hT, ht, ht1, hb⟩
    exact powerCancellation k q E lam C A hT ht)
  obtain ⟨hvn, hdn, hin⟩ :=
    numericalSupply_from_parts s k C C0 hv hd hi hs hk hC hC0 heta hrem
  obtain ⟨hboth, htorus, hcontainer⟩ := thermalSlab_assembly s k C C0 hkernel hcolor htrace hlimit
    hmeas (statisticDoubleCount s) hready hend hlaw hvn hdn hin
  exact ⟨hboth, torusPathJointSupply_assembly s htorus hlift hprojected, hcontainer⟩

theorem jointBound_base_mono (s : Spatial) (q : Parameters) (H depth : ℝ)
    (mu : Measure (Path q.N)) {p p' : ℝ} (hp : 0 ≤ p) (hpp : p ≤ p')
    (h : jointBound s q H p depth mu) : jointBound s q H p' depth mu := by
  intro A hA
  apply (h A hA).trans
  apply ENNReal.ofReal_le_ofReal
  gcongr

/-- Source's positive-base version, including p at least one. -/
def PaperJointSupplyStatement (s : Spatial) : Prop :=
  ∀ p : ℝ, 0 < p → ∃ H tb : ℝ, 0 < H ∧ tb ∈ Ioc 0 1 ∧
    ∀ t ∈ Ioc 0 tb, ∃ D0 : ℝ, 2 < D0 ∧
      ∀ (F : Family) (depth : ℝ), 12 < depth → ∀ q : Parameters,
        supplyPoint s F t D0 q → jointBound s q H p depth (oneSlabPaths q)
theorem paperJointSupply (s : Spatial) (h : BothSupplyStatement s) : PaperJointSupplyStatement s := by
  intro p hp
  let b : ℝ := min p (1/2)
  have hb : 0 < b := lt_min hp (by norm_num)
  have hb1 : b < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨H, tb, hH, htb, hq⟩ := h b hb hb1
  refine ⟨H, tb, hH, htb, ?_⟩
  intro t ht
  obtain ⟨D0, hD0, hpoint⟩ := hq t ht
  refine ⟨D0, hD0, ?_⟩
  intro F depth hd q hq
  exact jointBound_base_mono s q H depth (oneSlabPaths q) hb.le (min_le_left _ _)
    (hpoint F depth hd q hq)

end SFLean.Full.Thermal.Slab
