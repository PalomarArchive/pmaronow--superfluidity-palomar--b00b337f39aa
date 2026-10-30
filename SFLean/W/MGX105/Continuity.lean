module

public import SFLean.W.MGX105.SelfAdjoint
public import OAI.Analysis.HardSphere.Comparison.LaplaceIntegrand

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX105
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem bound_le_shift (p : Problem) : p.bound ≤ shift p := by
  have h : 0 ≤ (p.N : ℝ) * ‖p.field‖ ^ 2 * p.radius ^ 2 / 4 := by positivity
  dsimp only [shift]
  linarith

theorem shiftedTransition_clamp (p : Problem) (t : ℝ) :
    shiftedTransition p (max 0 t) = shiftedTransition p t := by
  simp only [shiftedTransition, transition_clamp, max_eq_right (le_max_left 0 t)]

theorem shiftedTransition_nonpos (p : Problem) {t : ℝ} (ht : t ≤ 0) :
    shiftedTransition p t = shiftedTransition p 0 := by
  rw [← shiftedTransition_clamp, max_eq_left ht]

theorem shiftedTransition_continuousAt_neg (p : Problem) (f : Hilbert p)
    {t : ℝ} (ht : t < 0) :
    ContinuousAt (fun s : ℝ => shiftedTransition p (max 0 s) f) t := by
  apply (continuousAt_const (y := shiftedTransition p 0 f)).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds ht] with s hs
  rw [max_eq_left hs.le]

theorem shiftedTransition_norm_le (hconstruction : N8ConstructionStatement)
    (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t) (f : Hilbert p) :
    ‖shiftedTransition p t f‖ ≤ ‖f‖ := by
  have hT : ‖transition p t f‖ ≤ Real.exp (p.bound * t) * ‖f‖ :=
    ((transition p t).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (hconstruction p hp t ht).2 (norm_nonneg f))
  have hE : Real.exp ((p.bound - shift p) * t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (bound_le_shift p)) ht
  change ‖(Real.exp (-shift p * max 0 t) : ℂ) • transition p t f‖ ≤ ‖f‖
  rw [max_eq_right ht, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-shift p * t) * (Real.exp (p.bound * t) * ‖f‖) :=
      mul_le_mul_of_nonneg_left hT (Real.exp_nonneg _)
    _ = Real.exp ((p.bound - shift p) * t) * ‖f‖ := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ ‖f‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hE (norm_nonneg f)

theorem shiftedTransition_add (p : Problem)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      transition p (s+t) = (transition p s).comp (transition p t))
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    shiftedTransition p (s+t) =
      (shiftedTransition p s).comp (shiftedTransition p t) := by
  have he : (Real.exp (-shift p * (s+t)) : ℂ) =
      (Real.exp (-shift p * s) : ℂ) * (Real.exp (-shift p * t) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  apply ContinuousLinearMap.ext
  intro f
  simp only [shiftedTransition, max_eq_right hs, max_eq_right ht,
    max_eq_right (add_nonneg hs ht), hadd s t hs ht,
    smul_apply, ContinuousLinearMap.comp_apply, map_smul,
    smul_smul, he]
  rw [mul_comm]

theorem shiftedTransition_continuous_of_add_and_zero
    (hconstruction : N8ConstructionStatement) (p : Problem) (hp : Valid p)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      transition p (s+t) = (transition p s).comp (transition p t))
    (hzero : ∀ f : Hilbert p,
      Tendsto (fun t : ℝ => shiftedTransition p t f) (𝓝 0)
        (𝓝 (shiftedTransition p 0 f))) (f : Hilbert p) :
    Continuous (fun t : ℝ => shiftedTransition p (max 0 t) f) := by
  exact OAI.HardSphere.semigroup_clamped_continuous (shiftedTransition p)
    (shiftedTransition_add p hadd) (shiftedTransition_norm_le hconstruction p hp) hzero f

end SFLean.Full.W.MGX105
