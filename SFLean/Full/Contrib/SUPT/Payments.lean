module

public import SFLean.Full.Contrib.SUPT.Series
public import SFLean.Full.Contrib.SUPT.Tests

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SFLean.Full.Contrib.SUPT
open SFLean.Full.Challenge.V2.Stiffness

def Payment (s : SpatialData) (k : SFLean.Full.Thermal.Slab.KernelConstants)
    (q : Job) (H p C C0 lam : ℝ) (j : SFLean.Full.Thermal.Slab.Trajectory) : Prop :=
  0 < lam ∧ SFLean.Full.Thermal.Slab.smallness k (native q)
    (SFLean.Full.Thermal.Slab.testEvent j) lam C0 ∧
    C*density q*SFLean.Full.Thermal.Slab.weightedEta k (native q)
      (SFLean.Full.Thermal.Slab.testEvent j) lam +
      SFLean.Full.Thermal.Slab.remainder k (native q) C - lam*threshold s q H j ≤ Real.log p

theorem linear_floor (r : ℝ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (a p : ℝ) (ha : 0 < a) (_hp : 0 < p) :
    ∃ D0 : ℝ, 3 ≤ D0 ∧ ∀ D, D0 ≤ D → -a*D+r D ≤ Real.log p := by
  obtain ⟨Dr, hDr⟩ := eventually_atTop.1 ((tendsto_order.1 hr).2 1 (by norm_num))
  refine ⟨max 3 (max Dr ((1-Real.log p)/a)), le_max_left _ _, ?_⟩
  intro D hD
  have h1 := hDr D ((le_max_left Dr _).trans ((le_max_right _ _).trans hD))
  have h2 := (div_le_iff₀ ha).mp ((le_max_right Dr _).trans ((le_max_right _ _).trans hD))
  linarith

theorem visitor_payments (heta : GaussianEtaStatement) (hgap : GaussianGapStatement)
    (s : SpatialData) (hs : GoodSpatial s) (k : SFLean.Full.Thermal.Slab.KernelConstants)
    (hk : SFLean.Full.Thermal.Slab.kernelConstantsValid k) (C C0 : ℝ) (hC : 0 < C)
    (hC0 : 0 < C0) (p : ℝ) (hp : 0 < p) :
    ∃ c H : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < H ∧
      ∀ t : Paths.Duration, t.val ≤ 1 → ∃ D0 : ℝ, 3 ≤ D0 ∧
        ∀ q, q.t = t → InRange s D0 q → Payment s k q H p C C0 (c*t.val) .visitors := by
  obtain ⟨B, hB, hb⟩ := heta k hk 1 (by norm_num)
  obtain ⟨Br, Dr, hBr, hDr, hr⟩ := uniform_remainder hgap s hs k hk C hC
  let c := min 1 ((C0*B)⁻¹)
  let H := C*B+1
  have hc : 0 < c := lt_min (by norm_num) (inv_pos.mpr (mul_pos hC0 hB))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcB : C0*B*c ≤ 1 := by
    change C0*B*min 1 ((C0*B)⁻¹) ≤ 1
    calc
      _ ≤ C0*B*(C0*B)⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _)
        (mul_pos hC0 hB).le
      _ = 1 := mul_inv_cancel₀ (ne_of_gt (mul_pos hC0 hB))
  refine ⟨c, H, hc, hc1, by dsimp [H]; positivity, ?_⟩
  intro t ht1
  let lam := c*t.val
  have hlam : 0 < lam := mul_pos hc t.property
  have hlam1 : lam ≤ 1 := by dsimp [lam]; nlinarith [t.property]
  obtain ⟨Dn, hDn, hn⟩ := linear_floor (logRemainder s C Br)
    (logRemainder_limit s C Br) lam p hlam hp
  refine ⟨max Dr Dn, hDr.trans (le_max_left _ _), ?_⟩
  intro q hqt hq
  have hq3 := inRange_mono s (hDr.trans (le_max_left _ _)) q hq
  have hqr := inRange_mono s (le_max_left _ _) q hq
  obtain ⟨hsum, hweight, hw, hu⟩ := hb (native q) .all lam
    (native_basic s hs q hq3) hlam hlam1
  simp only [SFLean.Full.Thermal.Slab.epsilon, Real.one_rpow, mul_one] at hw hu
  refine ⟨hlam, ⟨hsum, hweight, ?_⟩, ?_⟩
  · change C0/(2*q.t.val)*(∑' n, SFLean.Full.Thermal.Slab.eta k (native q) .all lam n) ≤ 1
    rw [hqt]
    calc
      _ ≤ C0/(2*t.val)*(B*lam) := mul_le_mul_of_nonneg_left hu
        (div_nonneg hC0.le (by linarith [t.property]))
      _ = C0*B*c/2 := by dsimp [lam]; field_simp [ne_of_gt t.property]
      _ ≤ 1 := by linarith
  · have hD : 0 ≤ density q := (density_pos q hq.2.1).le
    have hw' := mul_le_mul_of_nonneg_left hw (mul_nonneg hC.le hD)
    have hr' := hr q hqr
    have hn' := hn (density q) ((le_max_right _ _).trans hq.2.2.2.2.2.1)
    change C*density q*SFLean.Full.Thermal.Slab.weightedEta k (native q) .all lam +
      SFLean.Full.Thermal.Slab.remainder k (native q) C-lam*(H*density q) ≤ _
    dsimp [H] at *
    nlinarith

theorem diameter_payments (heta : GaussianEtaStatement) (hgap : GaussianGapStatement)
    (s : SpatialData) (hs : GoodSpatial s) (k : SFLean.Full.Thermal.Slab.KernelConstants)
    (hk : SFLean.Full.Thermal.Slab.kernelConstantsValid k) (C C0 : ℝ) (hC : 0 < C)
    (hC0 : 0 < C0) (p : ℝ) (hp : 0 < p) :
    ∃ tb : ℝ, 0 < tb ∧ tb ≤ 1 ∧ ∃ D0 : ℝ, 3 ≤ D0 ∧
      ∀ q, InRange s D0 q → q.t.val ≤ tb → ∀ H, Payment s k q H p C C0 1 .diameter := by
  obtain ⟨tb, htb, htb1, hb⟩ := diameter_cap heta s hs k hk C C0 hC hC0
  obtain ⟨Br, Dr, hBr, hDr, hr⟩ := uniform_remainder hgap s hs k hk C hC
  have hθ : 0 < s.theta := hs.1.1.2.2.2.1
  obtain ⟨Dn, hDn, hn⟩ := linear_floor (logRemainder s C Br)
    (logRemainder_limit s C Br) (s.theta/2) p (by positivity) hp
  refine ⟨tb, htb, htb1, max Dr Dn, hDr.trans (le_max_left _ _), ?_⟩
  intro q hq ht H
  obtain ⟨hsmall, hcost⟩ := hb q (inRange_mono s (hDr.trans (le_max_left _ _)) q hq) ht
  refine ⟨by norm_num, hsmall, ?_⟩
  have hD := density_pos q hq.2.1
  have hw := mul_le_mul_of_nonneg_right hcost hD.le
  have hr' := hr q (inRange_mono s (le_max_left _ _) q hq)
  have hn' := hn (density q) ((le_max_right _ _).trans hq.2.2.2.2.2.1)
  change C*density q*SFLean.Full.Thermal.Slab.weightedEta k (native q) .diameter 1 +
    SFLean.Full.Thermal.Slab.remainder k (native q) C-1*(s.theta*density q) ≤ _
  nlinarith

end SFLean.Full.Contrib.SUPT
