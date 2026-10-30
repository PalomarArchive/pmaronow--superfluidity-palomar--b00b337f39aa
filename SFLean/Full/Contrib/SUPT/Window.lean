module

public import SFLean.Full.Contrib.SUPT.Scales

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SFLean.Full.Contrib.SUPT
open SFLean.Full.Challenge.V2.Stiffness

theorem log_window_small (s : SpatialData) (_hs : GoodSpatial s) :
    ∃ D0 : ℝ, 3 ≤ D0 ∧ ∀ q, InRange s D0 q → q.T.val ≤ 1/4 := by
  have hlim : Tendsto (fun D : ℝ => (s.alpha0/16)/Real.log D) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  obtain ⟨D, hD⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (1/4) (by norm_num))
  refine ⟨max 3 D, le_max_left _ _, ?_⟩
  intro q hq
  exact hq.2.2.2.2.1.trans (hD _ ((le_max_right _ _).trans hq.2.2.2.2.2.1)).le

def logRemainder (s : SpatialData) (C B D : ℝ) : ℝ :=
  (4*C*B*(s.alpha0/16))/Real.log D

theorem logRemainder_limit (s : SpatialData) (C B : ℝ) :
    Tendsto (logRemainder s C B) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop Real.tendsto_log_atTop

/-- A weaker remainder than the source bound suffices, uniformly down to zero temperature. -/
theorem uniform_remainder (hgap : GaussianGapStatement) (s : SpatialData)
    (hs : GoodSpatial s) (k : SFLean.Full.Thermal.Slab.KernelConstants)
    (hk : SFLean.Full.Thermal.Slab.kernelConstantsValid k) (C : ℝ) (hC : 0 < C) :
    ∃ B D0 : ℝ, 0 < B ∧ 3 ≤ D0 ∧ ∀ q, InRange s D0 q →
      SFLean.Full.Thermal.Slab.remainder k (native q) C ≤
        logRemainder s C B (density q) := by
  obtain ⟨B, hB, hg⟩ := hgap
  obtain ⟨D0, hD0, hsmall⟩ := log_window_small s hs
  refine ⟨B, D0, hB, hD0, ?_⟩
  intro q hq
  have hT : 0 < q.T.val := q.T.property
  have ht : 0 < q.t.val := q.t.property
  have ht1 := hq.2.2.2.2.2.2.2
  have hTsmall := hsmall q hq
  let x := (2*(2*q.t.val)*q.T.val)⁻¹
  have hx : 1 ≤ x := (one_le_inv₀ (by positivity : 0 < 2*(2*q.t.val)*q.T.val)).mpr
    (by nlinarith)
  have hseries := hg k.m0 x hk.2.2.1 hx
  have heq : SFLean.Full.Thermal.Slab.gapSum k (native q) =
      ∑' n : ℕ, ((n:ℝ)+1)^3*Real.exp (-(k.m0+n)*x) := by
    rfl
  have hsum : SFLean.Full.Thermal.Slab.gapSum k (native q) ≤ B := by
    rw [heq]
    apply hseries.2.trans
    exact mul_le_of_le_one_right hB.le
      (Real.exp_le_one_iff.mpr (by nlinarith [hk.2.2.1]))
  have hsum0 : 0 ≤ SFLean.Full.Thermal.Slab.gapSum k (native q) := by
    unfold SFLean.Full.Thermal.Slab.gapSum
    exact tsum_nonneg fun n => by positivity
  have hheat0 : 0 ≤ SFLean.Full.Thermal.Slab.heatCorrection (native q).geometry := by
    change 0 ≤ ((q.K.val:ℝ)^3)⁻¹
    positivity
  have hheat1 : SFLean.Full.Thermal.Slab.heatCorrection (native q).geometry ≤ 1 := by
    change ((q.K.val:ℝ)^3)⁻¹ ≤ 1
    apply inv_le_one_of_one_le₀
    have hK : (1:ℝ) ≤ q.K.val := by exact_mod_cast (show 1 ≤ q.K.val from q.K.property)
    exact one_le_pow₀ hK
  have hpow : q.T.val^(3/2:ℝ) ≤ 1 :=
    Real.rpow_le_one hT.le (by linarith) (by norm_num)
  have hcore : SFLean.Full.Thermal.Slab.remainder k (native q) C ≤ 4*C*B*q.T.val := by
    change C*(2*q.t.val)*q.T.val*
      (SFLean.Full.Thermal.Slab.heatCorrection (native q).geometry+q.T.val^(3/2:ℝ))*
      SFLean.Full.Thermal.Slab.gapSum k (native q) ≤ _
    calc
      _ ≤ C*2*q.T.val*2*B := by gcongr <;> linarith
      _ = _ := by ring
  apply hcore.trans
  have hh := mul_le_mul_of_nonneg_left hq.2.2.2.2.1 (by positivity : 0 ≤ 4*C*B)
  simpa [logRemainder, mul_div_assoc] using hh

end SFLean.Full.Contrib.SUPT
