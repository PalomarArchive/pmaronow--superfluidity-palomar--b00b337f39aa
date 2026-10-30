module

public import SFLean.Full.Contrib.SUPC.Window
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SFLean.Full.Contrib.SUPC
open SFLean.Full.Challenge.V2.Stiffness SUPT

theorem irregular_root (k : SFLean.Full.Thermal.Slab.KernelConstants)
    (hk : SFLean.Full.Thermal.Slab.kernelConstantsValid k) (q : Job) (hD : 0 < density q) :
    SFLean.Full.Thermal.Slab.epsilon k (native q) .irregular^(1/3:ℝ) =
      (k.Cirregular q.t.val)^(1/3:ℝ)*density q^(-4:ℝ) := by
  change (k.Cirregular q.t.val*density q^(-12:ℝ))^(1/3:ℝ) = _
  rw [Real.mul_rpow (hk.2.2.2 q.t.val q.t.property).le (Real.rpow_pos_of_pos hD _).le,
    ←Real.rpow_mul hD.le]
  norm_num

theorem diameter_cap (heta : GaussianEtaStatement) (s : SpatialData) (hs : GoodSpatial s)
    (k : SFLean.Full.Thermal.Slab.KernelConstants)
    (hk : SFLean.Full.Thermal.Slab.kernelConstantsValid k) (C C0 : ℝ)
    (hC : 0 < C) (hC0 : 0 < C0) :
    ∃ tb : ℝ, 0 < tb ∧ tb ≤ 1 ∧ ∀ q, InRange s 3 q → q.t.val ≤ tb →
      SFLean.Full.Thermal.Slab.smallness k (native q) .diameter 1 C0 ∧
      C*SFLean.Full.Thermal.Slab.weightedEta k (native q) .diameter 1 ≤ s.theta/2 := by
  obtain ⟨B, hB, hb⟩ := heta k hk 1 (by norm_num)
  have hθ : 0 < s.theta := hs.1.1.2.2.2.1
  have hl := diameterWeight_limits k hk B
  have hev := ((tendsto_order.1 (hl.1.const_mul C)).2 (s.theta/2) (by simpa using div_pos hθ (by norm_num : (0:ℝ)<2))).and
    ((tendsto_order.1 (hl.2.const_mul (C0/2))).2 1 (by norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  refine ⟨min 1 (ε/2), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro q hq ht
  have htε : dist q.t.val 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos q.t.property]
    have hh := ht.trans (min_le_right 1 (ε/2))
    linarith
  have hp := hball htε (show q.t.val ∈ Ioi 0 from q.t.property)
  obtain ⟨hsum, hweight, hw, hu⟩ := hb (native q) .diameter 1 (native_basic s hs q hq)
    (by norm_num) le_rfl
  have hwe : B*1*SFLean.Full.Thermal.Slab.epsilon k (native q) .diameter^(1/3:ℝ) =
      diameterWeight k B q.t.val := by
    rw [diameterWeight_eq k hk]
    simp [SFLean.Full.Thermal.Slab.epsilon, native]
  rw [hwe] at hw hu
  refine ⟨⟨hsum, hweight, ?_⟩, (mul_le_mul_of_nonneg_left hw hC.le).trans hp.1.le⟩
  change C0/(2*q.t.val)*(∑' n, SFLean.Full.Thermal.Slab.eta k (native q) .diameter 1 n) ≤ 1
  calc
    _ ≤ C0/(2*q.t.val)*diameterWeight k B q.t.val :=
      mul_le_mul_of_nonneg_left hu
        (div_nonneg hC0.le (mul_nonneg (by norm_num) q.t.property.le))
    _ = (C0/2)*(diameterWeight k B q.t.val/q.t.val) := by ring
    _ ≤ 1 := hp.2.le

end SFLean.Full.Contrib.SUPC
