module

public import SFLean.Full.Contrib.SUPC.Payments

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SFLean.Full.Contrib.SUPC
open SFLean.Full.Challenge.V2.Stiffness SUPT

theorem irregular_payments (heta : GaussianEtaStatement) (hgap : GaussianGapStatement)
    (s : SpatialData) (hs : GoodSpatial s) (k : SFLean.Full.Thermal.Slab.KernelConstants)
    (hk : SFLean.Full.Thermal.Slab.kernelConstantsValid k) (C C0 : ℝ) (hC : 0 < C)
    (hC0 : 0 < C0) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (t : Paths.Duration) (_ht1 : t.val ≤ 1) :
    ∃ D0 : ℝ, 3 ≤ D0 ∧ ∀ q, q.t = t → InRange s D0 q →
      ∀ H, Payment s k q H p C C0 (1-Real.log p) .irregular := by
  let lam := 1-Real.log p
  have hlam : 0 < lam := by dsimp [lam]; linarith [Real.log_neg hp hp1]
  obtain ⟨B, hB, hb⟩ := heta k hk lam hlam
  obtain ⟨Br, Dr, hBr, hDr, hr⟩ := uniform_remainder hgap s hs k hk C hC
  let a := B*lam*(k.Cirregular t.val)^(1/3:ℝ)
  have ha : 0 < a := by
    dsimp [a]
    exact mul_pos (mul_pos hB hlam) (Real.rpow_pos_of_pos (hk.2.2.2 t.val t.property) _)
  have hlim4 : Tendsto (fun D : ℝ => (C0/(2*t.val))*a*D^(-4:ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<4)).const_mul ((C0/(2*t.val))*a)
  have hlim3 : Tendsto (fun D : ℝ => C*a*D^(-3:ℝ)+logRemainder s C Br D) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3)).const_mul (C*a)).add
      (logRemainder_limit s C Br)
  obtain ⟨Dn, hDn⟩ := eventually_atTop.1
    (((tendsto_order.1 hlim4).2 1 (by norm_num)).and
      ((tendsto_order.1 hlim3).2 1 (by norm_num)))
  refine ⟨max Dr Dn, hDr.trans (le_max_left _ _), ?_⟩
  intro q hqt hq H
  have hq3 := inRange_mono s (hDr.trans (le_max_left _ _)) q hq
  have hD : 0 < density q := density_pos q hq.2.1 hq.1
  obtain ⟨hsmall, hcost⟩ := hDn (density q) ((le_max_right _ _).trans hq.2.2.2.2.2.1)
  obtain ⟨hsum, hweight, hw, hu⟩ := hb (native q) .irregular lam
    (native_basic s hs q hq3) hlam le_rfl
  rw [irregular_root k hk q hD] at hw hu
  have heq : B*lam*((k.Cirregular q.t.val)^(1/3:ℝ)*density q^(-4:ℝ)) =
      a*density q^(-4:ℝ) := by rw [hqt]; dsimp [a]; ring
  rw [heq] at hw hu
  refine ⟨hlam, ⟨hsum, hweight, ?_⟩, ?_⟩
  · change C0/(2*q.t.val)*(∑' n, SFLean.Full.Thermal.Slab.eta k (native q) .irregular lam n) ≤ 1
    rw [hqt]
    calc
      _ ≤ C0/(2*t.val)*(a*density q^(-4:ℝ)) := mul_le_mul_of_nonneg_left hu
        (div_nonneg hC0.le (by linarith [t.property]))
      _ = C0/(2*t.val)*a*density q^(-4:ℝ) := by ring
      _ ≤ 1 := hsmall.le
  · have hw' := mul_le_mul_of_nonneg_left hw (mul_nonneg hC.le hD.le)
    have hpow : density q*density q^(-4:ℝ) = density q^(-3:ℝ) := by
      calc
        _ = density q^(1:ℝ)*density q^(-4:ℝ) := by rw [Real.rpow_one]
        _ = density q^((1:ℝ)+ -4) := (Real.rpow_add hD _ _).symm
        _ = _ := by norm_num
    have he : C*density q*(a*density q^(-4:ℝ)) = C*a*density q^(-3:ℝ) := by
      rw [←hpow]; ring
    rw [he] at hw'
    have hr' := hr q (inRange_mono s (le_max_left _ _) q hq)
    change C*density q*SFLean.Full.Thermal.Slab.weightedEta k (native q) .irregular lam +
      SFLean.Full.Thermal.Slab.remainder k (native q) C-lam*1 ≤ _
    dsimp [lam] at *
    linarith

end SFLean.Full.Contrib.SUPC
