module

public import SFLean.W.AMM12.Numerical

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.AMM12
open SFLean.Full.Thermal.Slab SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.AMM12

theorem exitKernelGaussian_of_halfBridge
    (hbridge : FirstHalfBridgeDominationStatement)
    (C c U : ℝ) (hC : 0 < C) (hc : 0 < c)
    (htail : ∀ u k y, 0 < u → u ≤ U →
      motion u y {w | k ≤ halfExitCount w} ≤
        ENNReal.ofReal (C*Real.exp (-c*(k:ℝ)^2/u))) :
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧
      ∀ s : Spatial, ∀ j : KernelJob, basicRanges j.q → 2*j.q.t ≤ U →
        unmarkedKernel s j ≤ ENNReal.ofReal
          (B*j.q.t^(-3/2 : ℝ)*Real.exp (-d*(j.n:ℝ)^2/j.q.t)) := by
  obtain ⟨H, hH, hdom⟩ := hbridge
  refine ⟨2*H*C, c/8, by positivity, by positivity, ?_⟩
  intro s j hq hU
  rcases hq with ⟨hg, _, _, _, _, _, ht, ht1, _⟩
  let B : Set SinglePath := {w | halfThreshold j.n ≤ halfExitCount w}
  have hB : FirstHalfEvent B := halfExitTail_firstHalfEvent _
  have hf := hdom j.q.geometry hg j.q.t ht ht1 B hB j.y j.z false
  have hr := hdom j.q.geometry hg j.q.t ht ht1 B hB j.y j.z true
  simp only [Bool.false_eq_true, ite_false, ite_true] at hf hr
  have hy := htail (2*j.q.t) (halfThreshold j.n) j.y (by positivity) hU
  have hz := htail (2*j.q.t) (halfThreshold j.n) j.z (by positivity) hU
  have ha : 0 ≤ H*j.q.t^(-3/2 : ℝ) := by positivity
  have hb : 0 ≤ C*Real.exp (-c*(halfThreshold j.n:ℝ)^2/(2*j.q.t)) := by positivity
  calc
    unmarkedKernel s j ≤ _ := unmarkedKernel_le_halfTails s j
    _ ≤ ENNReal.ofReal (H*j.q.t^(-3/2 : ℝ)) *
          ENNReal.ofReal (C*Real.exp (-c*(halfThreshold j.n:ℝ)^2/(2*j.q.t))) +
        ENNReal.ofReal (H*j.q.t^(-3/2 : ℝ)) *
          ENNReal.ofReal (C*Real.exp (-c*(halfThreshold j.n:ℝ)^2/(2*j.q.t))) :=
      add_le_add (hf.trans (mul_le_mul_right hy _)) (hr.trans (mul_le_mul_right hz _))
    _ = ENNReal.ofReal ((2*H*C)*j.q.t^(-3/2 : ℝ)*
          Real.exp (-c*(halfThreshold j.n:ℝ)^2/(2*j.q.t))) := by
      rw [← ENNReal.ofReal_mul ha,
        ← ENNReal.ofReal_add (mul_nonneg ha hb) (mul_nonneg ha hb)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal ((2*H*C)*j.q.t^(-3/2 : ℝ)*
          Real.exp (-(c/8)*(j.n:ℝ)^2/j.q.t)) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (halfThreshold_gaussian c j.q.t hc.le ht j.n)
        (by positivity)

theorem kernelEstimateSelection_of_gaussian (B d : ℝ) (hB : 0 < B) (hd : 0 < d)
    (hkernel : ∀ s : Spatial, ∀ j : KernelJob, basicRanges j.q →
      unmarkedKernel s j ≤ ENNReal.ofReal
        (B*j.q.t^(-3/2 : ℝ)*Real.exp (-d*(j.n:ℝ)^2/j.q.t)))
    (s : Spatial) :
    SFLean.Full.Fix2.THM2.kernelEstimateSelection s
      (fun k => ∀ j, kernelJobValid s k j →
        unmarkedKernel s j ≤ ENNReal.ofReal
          (k.C*j.q.t^(-3/2 : ℝ)*Real.exp (-k.c*(j.n:ℝ)^2/j.q.t))) := by
  intro _ _
  refine ⟨B, d, hB, hd, (fun _ => 1), (fun _ => 0), ?_, ?_⟩
  · intro t _
    norm_num
  · intro k _ hBC hcd _ _ j hj
    exact (hkernel s j hj.1).trans (ENNReal.ofReal_le_ofReal
      (gaussianEnvelope_mono B k.C d k.c j.q.t j.n hB.le hBC hcd
        hj.1.2.2.2.2.2.2.1))

theorem ExitKernelSelectionStatement_of_residuals
    (hbridge : FirstHalfBridgeDominationStatement)
    (hext : ExitLaplaceExtensionStatement) :
    SFLean.Full.Contrib.AMM.ExitKernelSelectionStatement := by
  intro hexit s
  obtain ⟨C, c, hC, hc, htail⟩ := hext hexit
  obtain ⟨B, d, hB, hd, hkernel⟩ := exitKernelGaussian_of_halfBridge hbridge C c 2 hC hc htail
  apply kernelEstimateSelection_of_gaussian B d hB hd _ s
  intro s j hj
  exact hkernel s j hj (by linarith [hj.2.2.2.2.2.2.2.1])

theorem shortTimeSelection_of_halfBridge
    (hbridge : FirstHalfBridgeDominationStatement) (hexit : ExitLaplaceStatement)
    (s : Spatial) :
    SFLean.Full.Fix2.THM2.kernelEstimateSelection s
      (fun k => ∀ j, kernelJobValid s k j → j.q.t ≤ 1/2 →
        unmarkedKernel s j ≤ ENNReal.ofReal
          (k.C*j.q.t^(-3/2 : ℝ)*Real.exp (-k.c*(j.n:ℝ)^2/j.q.t))) := by
  obtain ⟨C, c, hC, hc, htail⟩ := hexit
  obtain ⟨B, d, hB, hd, hkernel⟩ := exitKernelGaussian_of_halfBridge hbridge C c 1 hC hc htail
  intro _ _
  refine ⟨B, d, hB, hd, (fun _ => 1), (fun _ => 0), ?_, ?_⟩
  · intro t _
    norm_num
  · intro k _ hBC hcd _ _ j hj ht
    exact (hkernel s j hj.1 (by linarith)).trans (ENNReal.ofReal_le_ofReal
      (gaussianEnvelope_mono B k.C d k.c j.q.t j.n hB.le hBC hcd
        hj.1.2.2.2.2.2.2.1))

end SFLean.Full.W.AMM12
