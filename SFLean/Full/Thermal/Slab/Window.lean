module

public import SFLean.Full.Thermal.Slab.TrajectoryTests
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Appendix B scalar interfaces; no gas-temperature monotonicity is asserted. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Thermal.Slab

def uniformRemainder (s : Spatial) (k : KernelConstants) (C D : ℝ) : ℝ :=
  C*((s.alpha0/16)/Real.log D + (s.alpha0/16)^(5/2:ℝ)/(Real.log D)^(5/2:ℝ))*
    D^(-k.m0/(4*(s.alpha0/16)))
def GaussianEtaSumStatement (k : KernelConstants) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ B : ℝ, 0 < B ∧ ∀ q E lam,
    basicRanges q → 0 < lam → lam ≤ L →
    Summable (eta k q E lam) ∧
    Summable (fun n : ℕ => ((n:ℝ)+1)^3*eta k q E lam n) ∧
    weightedEta k q E lam ≤ B*lam*epsilon k q E^(1/3:ℝ) ∧
    (∑' n, eta k q E lam n) ≤ B*lam*epsilon k q E^(1/3:ℝ)
def GaussianGapSeriesStatement : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ m x : ℝ, 2 ≤ m → 1 ≤ x →
    Summable (fun n : ℕ => ((n:ℝ)+1)^3*Real.exp (-(m+n)*x)) ∧
    (∑' n : ℕ, ((n:ℝ)+1)^3*Real.exp (-(m+n)*x)) ≤ B*Real.exp (-m*x)
def TemperatureMonotonicityStatement : Prop :=
  ∀ a m : ℝ, 0 < a → 0 < m →
    MonotoneOn (fun T : ℝ => T^a*Real.exp (-m/(4*T))) (Ioi 0)
def UniformRemainderStatement (s : Spatial) (k : KernelConstants) (C : ℝ) : Prop :=
  ∃ B D0 : ℝ, 0 < B ∧ 2 < D0 ∧
    (∀ D : ℝ, D0 ≤ D → 0 ≤ uniformRemainder s k B D) ∧
    Tendsto (uniformRemainder s k B) atTop (nhds 0) ∧
    ∀ (F : Family) t q, 0 < t → t ≤ 1 → supplyPoint s F t D0 q →
      remainder k q C ≤ uniformRemainder s k B (density q)
def OldWindowContainmentStatement : Prop :=
  ∀ tau : ℝ, 0 < tau → ∃ D0 : ℝ, 2 < D0 ∧ ∀ D : ℝ, D0 ≤ D → D⁻¹ ≤ tau/Real.log D
def NumericalSupplyFromSeriesStatement (s : Spatial) (k : KernelConstants) (C C0 : ℝ) : Prop :=
  spatialRanges s → kernelConstantsValid k → 0 < C → 0 < C0 →
  GaussianEtaSumStatement k → UniformRemainderStatement s k C →
  VisitorNumericsStatement s k C C0 ∧ DiameterNumericsStatement s k C C0 ∧
    IrregularNumericsStatement s k C C0

def VisitorNumericsFromSeriesStatement (s : Spatial) (k : KernelConstants) (C C0 : ℝ) : Prop :=
  spatialRanges s → kernelConstantsValid k → 0 < C → 0 < C0 →
  GaussianEtaSumStatement k → UniformRemainderStatement s k C →
    VisitorNumericsStatement s k C C0
def DiameterNumericsFromSeriesStatement (s : Spatial) (k : KernelConstants) (C C0 : ℝ) : Prop :=
  spatialRanges s → kernelConstantsValid k → 0 < C → 0 < C0 →
  GaussianEtaSumStatement k → UniformRemainderStatement s k C →
    DiameterNumericsStatement s k C C0
def IrregularNumericsFromSeriesStatement (s : Spatial) (k : KernelConstants) (C C0 : ℝ) : Prop :=
  spatialRanges s → kernelConstantsValid k → 0 < C → 0 < C0 →
  GaussianEtaSumStatement k → UniformRemainderStatement s k C →
    IrregularNumericsStatement s k C C0

theorem numericalSupply_from_parts (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (hv : VisitorNumericsFromSeriesStatement s k C C0)
    (hd : DiameterNumericsFromSeriesStatement s k C C0)
    (hi : IrregularNumericsFromSeriesStatement s k C C0) :
    NumericalSupplyFromSeriesStatement s k C C0 := by
  intro hs hk hC hC0 heta hrem
  exact ⟨hv hs hk hC hC0 heta hrem, hd hs hk hC hC0 heta hrem, hi hs hk hC hC0 heta hrem⟩

theorem oldWindowContainment : OldWindowContainmentStatement := by
  intro tau htau
  have hlim : Tendsto (fun D : ℝ => Real.log D/D) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  obtain ⟨D1, hD1⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 tau htau)
  refine ⟨max D1 3, lt_of_lt_of_le (by norm_num : (2:ℝ) < 3) (le_max_right _ _), ?_⟩
  intro D hD
  have h3 : (3:ℝ) ≤ D := (le_max_right D1 3).trans hD
  have hlog : 0 < Real.log D := Real.log_pos (by linarith)
  apply (le_div_iff₀ hlog).mpr
  have hbound := (hD1 D ((le_max_left D1 3).trans hD)).le
  simpa only [div_eq_mul_inv, mul_comm] using hbound

def oldSupplyPoint (s : Spatial) (F : Family) (t D0 : ℝ) (q : Parameters) : Prop :=
  familyGeometry F q.geometry ∧ q.t = t ∧ 0 < q.N ∧ alphaWindow s q ∧
  0 < q.T ∧ q.T ≤ (density q)⁻¹ ∧ D0 ≤ density q ∧ delta q < beta q
def OldWindowSupplyStatement (s : Spatial) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ H tb : ℝ, 0 < H ∧ tb ∈ Ioc 0 1 ∧
    ∀ t ∈ Ioc 0 tb, ∃ D0 : ℝ, 2 < D0 ∧
      ∀ (F : Family) (depth : ℝ), 12 < depth → ∀ q : Parameters,
        oldSupplyPoint s F t D0 q → jointBound s q H p depth (oneSlabPaths q)
theorem oldWindowSupply (s : Spatial) (hs : spatialRanges s) (h : BothSupplyStatement s) :
    OldWindowSupplyStatement s := by
  have htau : 0 < s.alpha0/16 := by have ha := hs.1; linarith
  obtain ⟨Dw, hDw, hwindow⟩ := oldWindowContainment (s.alpha0/16) htau
  intro p hp hp1
  obtain ⟨H, tb, hH, htb, hfamily⟩ := h p hp hp1
  refine ⟨H, tb, hH, htb, ?_⟩
  intro t ht
  obtain ⟨Db, hDb, hbase⟩ := hfamily t ht
  refine ⟨Db+Dw, by linarith, ?_⟩
  intro F depth hdepth q hq
  rcases hq with ⟨hg, hqt, hN, ha, hT, hOld, hD, hb⟩
  apply hbase F depth hdepth q
  refine ⟨hg, hqt, hN, ha, hT, ?_, by linarith, hb⟩
  exact hOld.trans (hwindow (density q) (by linarith))

end SFLean.Full.Thermal.Slab
