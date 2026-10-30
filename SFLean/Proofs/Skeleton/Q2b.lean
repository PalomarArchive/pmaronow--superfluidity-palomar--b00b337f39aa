module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import SFLean.Statements.Skeleton.Nodes

@[expose] public section

/-!
Theorem 1.1 (`thm:main-stiffness`), the limit passage in Chapter 10.
Source: `09-proof-stiffness.tex:211–218`, manuscript commit `edaf382`.
The temperature threshold is used only where its value is positive.
-/

noncomputable section

open Filter
open scoped Topology

namespace SFLean.Skeleton

/-- The scaled density is continuous at every positive physical density. -/
theorem q2b_drho_continuous_at (α0 a ρ : ℝ) (ha : 0 < a) (hρ : 0 < ρ) :
    ContinuousAt (Drho α0 a) ρ := by
  have hp : ρ * a ^ 3 ≠ 0 := ne_of_gt (mul_pos hρ (pow_pos ha 3))
  exact continuousAt_const.mul
    ((continuousAt_id.mul_const (a ^ 3)).rpow_const (Or.inl hp))

/-- Positive threshold temperature ensures continuity at the density in question. -/
theorem q2b_tstar_continuous_at (α0 a ρ : ℝ) (hα0 : 0 < α0)
    (ha : 0 < a) (hρ : 0 < ρ) (hTstar : 0 < Tstar kappaT α0 a ρ) :
    ContinuousAt (Tstar kappaT α0 a) ρ := by
  have hD : 0 < Drho α0 a ρ :=
    mul_pos (Real.rpow_pos_of_pos hα0 _) (Real.rpow_pos_of_pos (mul_pos hρ (pow_pos ha 3)) _)
  have hlog : Real.log (Drho α0 a ρ) ≠ 0 := by
    intro hz
    have hzT : Tstar kappaT α0 a ρ = 0 := by simp [Tstar, hz]
    linarith
  exact ((continuousAt_const.mul continuousAt_id).mul_const a).div
    ((Real.continuousAt_log (ne_of_gt hD)).comp (q2b_drho_continuous_at α0 a ρ ha hρ))
    hlog

/-- The uniform finite size estimate applies eventually along each sequence. -/
theorem q2b_eventual_stiffness (W : World) (α0 c0 c1 : ℝ) (hα0 : 2 ≤ α0)
    (hUniform : UniformStiffnessHolds W α0 c0 c1) :
    EventualStiffnessHolds W α0 c0 c1 := by
  intro a ρ ha hρ hsmall T hT hTstar N L hseq
  have hhalf : 0 < ρ / 2 := by linarith
  have hinterval : ρ / 2 ≤ 2 * ρ := by linarith
  have hsmall' : (2 * ρ) * a ^ 3 ≤ 2 * c0 := by nlinarith
  obtain ⟨L0, hL0, hbound⟩ := hUniform a (ρ / 2) (2 * ρ) ha hhalf hinterval hsmall'
  have eL : ∀ᶠ k in atTop, L0 ≤ L k := hseq.2.1.eventually_ge_atTop L0
  have eN : ∀ᶠ k in atTop, 0 < (N k : ℝ) :=
    hseq.1.eventually (eventually_gt_atTop 0)
  have eρ : ∀ᶠ k in atTop, density .torus (N k) (L k) ∈ Set.Ioo (ρ / 2) (2 * ρ) :=
    hseq.2.2.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hc : ContinuousAt (Tstar kappaT α0 a) ρ :=
    q2b_tstar_continuous_at α0 a ρ (by linarith) ha hρ (hT.trans hTstar)
  have eT : ∀ᶠ k in atTop, T < Tstar kappaT α0 a (density .torus (N k) (L k)) :=
    (hc.tendsto.comp hseq.2.2).eventually_const_lt hTstar
  filter_upwards [eL, eN, eρ, eT] with k hL hN hden htemp
  have hNk : 0 < N k := by exact_mod_cast hN
  exact ⟨hL0.trans_le hL, hNk,
    hbound (L k) hL (N k) ⟨hden.1.le, hden.2.le⟩ T hT htemp.le⟩

/-- The moving lower bound and the winding identity give both lower limits. -/
theorem q2b_main_stiffness (W : World) (α0 c0 c1 : ℝ)
    (hComparison : NodeLiminfComparisonStatement) (hI : SkeletonImports W)
    (hEventual : EventualStiffnessHolds W α0 c0 c1) :
    MainStiffnessHolds W α0 c0 c1 := by
  intro a ρ ha hρ hsmall T hT hTstar N L hseq
  have he := hEventual a ρ ha hρ hsmall T hT hTstar N L hseq
  have hg : Tendsto
      (fun k => c1 * (density .torus (N k) (L k) * a ^ 3) ^ (3 / 8 : ℝ))
      atTop (𝓝 (c1 * (ρ * a ^ 3) ^ (3 / 8 : ℝ))) := by
    exact tendsto_const_nhds.mul
      ((hseq.2.2.mul_const (a ^ 3)).rpow_const (Or.inl
        (ne_of_gt (mul_pos hρ (pow_pos ha 3)))))
  have hle : ∀ᶠ k in atTop,
      c1 * (density .torus (N k) (L k) * a ^ 3) ^ (3 / 8 : ℝ) ≤
        (W.bose .torus (N k) (L k) a T).fs :=
    he.mono fun _ hk => hk.2.2.2
  have hub : ∀ᶠ k in atTop, (W.bose .torus (N k) (L k) a T).fs ≤ 1 :=
    he.mono fun k hk =>
      (hI.windingIdentity (N k) (L k) a T hk.2.1 hk.1 ha hT hk.2.2.1).2.2
  exact hComparison _ _ _ 1 hg hle hub

/-- Q2b: the exact frozen contract, with its given node and citation hypotheses. -/
theorem node_q2b (W : World) : NodeQ2bStatement W := by
  intro hComparison hI α0 c0 c1 hα0 _hc0 _hc1 hUniform
  have he := q2b_eventual_stiffness W α0 c0 c1 hα0 hUniform
  exact ⟨he, q2b_main_stiffness W α0 c0 c1 hComparison hI he⟩

end SFLean.Skeleton
