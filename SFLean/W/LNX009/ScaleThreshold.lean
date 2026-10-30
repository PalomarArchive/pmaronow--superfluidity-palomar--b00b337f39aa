module

public import SFLean.Full.NCRI.BridgeNodes
public import OAI.Analysis.HardSphere.Bridges.Geometry

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology

namespace SFLean.Full.W.LNX009

theorem ScaleThresholdStatement_holds : SFLean.Full.NCRI.ScaleThresholdStatement := by
  intro s hs t ht C hC
  have hα₀ : 0 < s.alpha0 := by
    have := hs.1.1
    linarith
  have hb : 0 < s.b := hs.1.2.2.2.2.1.1
  have hA : 0 < 4*s.alpha0 := by positivity
  have hclose : Tendsto (fun D : ℝ => s.b*D^(-(1/3) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).const_mul s.b
  have hradius : Tendsto (fun D : ℝ => (4*s.alpha0)/D) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (4*s.alpha0)
  have hCradius : Tendsto (fun D : ℝ => C*((4*s.alpha0)/D)) atTop (𝓝 0) := by
    simpa using hradius.const_mul C
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp
    ((OAI.HardSphere.Bridge.source_trial_geometry hA hb ht.1).and
      ((hclose.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      ((hradius.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32))).and
      ((hCradius.eventually (gt_mem_nhds ht.1)).and
      (tendsto_inv_atTop_zero.eventually (gt_mem_nhds (by linarith [ht.1] : (0:ℝ) < t/4)))))))
  refine ⟨max 3 D₁, by linarith [le_max_left (3:ℝ) D₁], ?_⟩
  intro D hD α hα
  obtain ⟨hg, hc, hrsmall, hCr, hinv⟩ := hD₁ D ((le_max_right _ _).trans hD)
  have hDpos : 0 < D := by linarith [le_max_left (3:ℝ) D₁]
  have hαpos : 0 < α := by linarith [hα.1]
  have hαA : α ≤ 4*s.alpha0 := by linarith [hα.2]
  have h2αA : 2*α ≤ 4*s.alpha0 := by linarith [hα.2]
  obtain ⟨_, hn, _, _, hτ, hnr, _, _, hτD, _, _, _, _, _, hiso⟩ :=
    hg α hαpos hαA
  have hsmall := (hg (2*α) (by positivity) h2αA).2.2.2.1
  let r := α/D
  let n := ⌈t/r^2⌉₊
  have hr : 0 < r := div_pos hαpos hDpos
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrA : r ≤ (4*s.alpha0)/D :=
    div_le_div_of_nonneg_right hαA hDpos.le
  change r^2/2 ≤ t/(n:ℝ) ∧ t/(n:ℝ) ≤ D⁻¹/2 ∧ D⁻¹ < t/4 ∧
    r*D^(1/12:ℝ) < 1 ∧ C*(t/(n:ℝ))/t ≤ r ∧
    r < 3*SFLean.Full.NCRI.closeScale s D/4 ∧
    2*SFLean.Full.NCRI.closeScale s D < 1 ∧ r < 1/32
  refine ⟨?_, by linarith, hinv, ?_, ?_, ?_, by dsimp [SFLean.Full.NCRI.closeScale]; linarith, hrA.trans_lt hrsmall⟩
  · apply (le_div_iff₀ hnpos).mpr
    nlinarith [hnr]
  · have he : (2*α/D)*D^(1/12:ℝ) = 2*(r*D^(1/12:ℝ)) := by
      dsimp [r]
      ring
    rw [he] at hsmall
    linarith
  · apply (div_le_iff₀ ht.1).mpr
    have hCr' : C*r ≤ t :=
      (mul_le_mul_of_nonneg_left hrA hC).trans hCr.le
    calc
      C*(t/(n:ℝ)) ≤ C*r^2 := mul_le_mul_of_nonneg_left hτ hC
      _ ≤ r*t := by nlinarith [mul_le_mul_of_nonneg_right hCr' hr.le]
  · dsimp [SFLean.Full.NCRI.closeScale]
    dsimp only [r]
    linarith

end SFLean.Full.W.LNX009
