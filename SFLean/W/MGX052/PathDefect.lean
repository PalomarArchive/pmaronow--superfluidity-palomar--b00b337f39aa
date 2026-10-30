module

public import SFLean.W.MGX052.FreePairing
public import SFLean.W.MGX052.PhaseEstimate

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX052
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem timeLaw_probability : IsProbabilityMeasure timeLaw := by
  have hm : Measurable clampTime := by
    apply Continuous.measurable
    exact Continuous.subtype_mk (by fun_prop) _
  constructor
  rw [timeLaw, SFLean.Full.W.OPW001.realLebesgue_eq, Measure.map_apply hm MeasurableSet.univ]
  norm_num

theorem potentialIntegral_lower (p : Problem) (hp : Valid p) {t : ℝ} (ht : 0 ≤ t)
    (x : Path p) : -p.bound * t ≤ potentialIntegral p t x := by
  let := timeLaw_probability
  have hm : AEStronglyMeasurable (fun s => p.potential (x s)) timeLaw :=
    (hp.2.2.2.1.comp x.continuous.measurable).aestronglyMeasurable
  have hi : Integrable (fun s => p.potential (x s)) timeLaw :=
    (integrable_const p.bound).mono' hm (ae_of_all _ fun s => hp.2.2.2.2.2.1 (x s))
  have hlo : -p.bound ≤ ∫ s, p.potential (x s) ∂timeLaw := by
    have h := integral_mono (integrable_const (-p.bound)) hi
      (fun s => (abs_le.mp (hp.2.2.2.2.2.1 (x s))).1)
    simpa using h
  dsimp only [potentialIntegral]
  nlinarith [mul_le_mul_of_nonneg_left hlo ht]

def shiftedMultiplier (p : Problem) (t : ℝ) (x : Path p) : ℂ :=
  (Real.exp (-shift p * t) : ℂ) * multiplier p t x

theorem radialWeight_le (p : Problem) (hp : Valid p) {t : ℝ} (ht : 0 ≤ t)
    (x : Path p) : Real.exp (-shift p * t - potentialIntegral p t x) ≤ 1 := by
  have hs : p.bound ≤ shift p := by
    dsimp only [shift]
    exact le_add_of_nonneg_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  have hpot := potentialIntegral_lower p hp ht x
  have hshift := mul_le_mul_of_nonneg_right hs ht
  linarith

theorem shiftedMultiplier_survives (p : Problem) (t : ℝ) (x : Path p)
    (hx : x ∈ survival p) :
    shiftedMultiplier p t x =
      (Real.exp (-shift p * t - potentialIntegral p t x) : ℂ) *
        Complex.exp (Complex.I * (-(inner ℝ p.field (pathArea p x)) : ℝ)) := by
  unfold shiftedMultiplier
  dsimp only [multiplier]
  rw [indicator_of_mem hx, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem shiftedMultiplier_vanishes (p : Problem) (t : ℝ) (x : Path p)
    (hx : x ∉ survival p) : shiftedMultiplier p t x = 0 := by
  unfold shiftedMultiplier
  dsimp only [multiplier]
  rw [indicator_of_notMem hx, mul_zero]

theorem shifted_pairing (h8 : N8ConstructionStatement) (p : Problem) (hp : Valid p)
    {t : ℝ} (ht : 0 ≤ t) (u v : Hilbert p) :
    Integrable (fun x => star (u (x Paths.zeroTime)) * shiftedMultiplier p t x *
      v (x Paths.oneTime)) (freeLaw p t) ∧
    inner ℂ u (shiftedTransition p t v) = ∫ x,
      star (u (x Paths.zeroTime)) * shiftedMultiplier p t x * v (x Paths.oneTime) ∂freeLaw p t := by
  have hi := ((h8 p hp t ht).1 u v).1
  have he := ((h8 p hp t ht).1 u v).2
  have heq : (fun x => star (u (x Paths.zeroTime)) * shiftedMultiplier p t x *
      v (x Paths.oneTime)) =
      fun x => (Real.exp (-shift p * t) : ℂ) * pathPairing p t u v x := by
    funext x
    dsimp only [shiftedMultiplier, pathPairing]
    ring
  rw [heq]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, ← he, shiftedTransition, max_eq_right ht,
    smul_apply, inner_smul_right]

theorem endpoint_sq_integrable (p : Problem) (t : ℝ) (u : Hilbert p) (s : Paths.Time) :
    Integrable (fun x : Path p => ‖u (x s)‖ ^ 2) (freeLaw p t) :=
  ((Lp.memLp u).comp_measurePreserving (endpoint_preserving p t s)).norm.integrable_sq

theorem endpoint_sq_integral (p : Problem) (t : ℝ) (u : Hilbert p) (s : Paths.Time) :
    (∫ x : Path p, ‖u (x s)‖ ^ 2 ∂freeLaw p t) = ‖u‖ ^ 2 := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (endpointPull p t s u) (endpointPull p t s u)
  calc
    _ = ∫ x, (inner ℂ (endpointPull p t s u x) (endpointPull p t s u x)).re ∂freeLaw p t := by
      apply integral_congr_ae
      filter_upwards [endpointPull_ae p t s u] with x hx
      rw [hx]
      exact norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = (inner ℂ (endpointPull p t s u) (endpointPull p t s u)).re := by
      simpa only [L2.inner_def, RCLike.re_to_complex] using integral_re hi
    _ = ‖endpointPull p t s u‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        (norm_sq_eq_re_inner (𝕜 := ℂ) (endpointPull p t s u)).symm
    _ = _ := by rw [LinearIsometry.norm_map]

theorem path_reflection_bound (p : Problem) (hp : Valid p) {t : ℝ} (ht : 0 ≤ t)
    (u : Hilbert p) (x : Path p) :
    ‖u (x Paths.zeroTime)‖ ^ 2 + ‖u (x Paths.oneTime)‖ ^ 2 -
        2 * (star (u (x Paths.zeroTime)) * u (x Paths.oneTime)).re ≤
      4 * (‖u (x Paths.zeroTime)‖ ^ 2 + ‖u (x Paths.oneTime)‖ ^ 2 -
        2 * (star (u (x Paths.zeroTime)) * shiftedMultiplier p t x * u (x Paths.oneTime)).re) +
      2 * (survival p).indicator (fun x : Path p =>
        (inner ℝ p.field (pathArea p x)) ^ 2 * ‖u (x Paths.zeroTime)‖ ^ 2) x := by
  classical
  have hid := norm_sub_sq (𝕜 := ℂ) (u (x Paths.zeroTime)) (u (x Paths.oneTime))
  have hre : inner ℂ (u (x Paths.zeroTime)) (u (x Paths.oneTime)) =
      star (u (x Paths.zeroTime)) * u (x Paths.oneTime) := by
    rw [RCLike.inner_apply, mul_comm]
    rfl
  rw [hre, RCLike.re_to_complex] at hid
  by_cases hx : x ∈ survival p
  · have h := damped_phase_reflection (u (x Paths.zeroTime)) (u (x Paths.oneTime))
      (-inner ℝ p.field (pathArea p x))
      (Real.exp (-shift p * t - potentialIntegral p t x))
      (Real.exp_pos _).le (radialWeight_le p hp ht x)
    rw [shiftedMultiplier_survives p t x hx, indicator_of_mem hx]
    rw [neg_sq] at h
    nlinarith only [h, hid]
  · rw [shiftedMultiplier_vanishes p t x hx, indicator_of_notMem hx]
    simp only [mul_zero, zero_mul, Complex.zero_re, sub_zero, add_zero]
    have hs := norm_add_sq_le_two (u (x Paths.zeroTime)) (-u (x Paths.oneTime))
    rw [norm_neg, ← sub_eq_add_neg] at hs
    nlinarith [sq_nonneg ‖u (x Paths.zeroTime)‖, sq_nonneg ‖u (x Paths.oneTime)‖]

theorem heatDefect_le_phaseIntegral (h8 : N8ConstructionStatement)
    (p : Problem) (hp : Valid p) {t : ℝ} (ht : 0 ≤ t) (u : Hilbert p)
    (hA : Integrable ((survival p).indicator (fun x : Path p =>
      (inner ℝ p.field (pathArea p x)) ^ 2 * ‖u (x Paths.zeroTime)‖ ^ 2)) (freeLaw p t)) :
    heatDefect p t u ≤ 4 * magneticDefect p t u +
      ∫ x, (survival p).indicator (fun x : Path p =>
        (inner ℝ p.field (pathArea p x)) ^ 2 * ‖u (x Paths.zeroTime)‖ ^ 2) x ∂freeLaw p t := by
  let A := (survival p).indicator (fun x : Path p =>
    (inner ℝ p.field (pathArea p x)) ^ 2 * ‖u (x Paths.zeroTime)‖ ^ 2)
  have hf := (freeOperator_pairing p t u u).1
  obtain ⟨hm, hem⟩ := shifted_pairing h8 p hp ht u u
  have h0 := endpoint_sq_integrable p t u Paths.zeroTime
  have h1 := endpoint_sq_integrable p t u Paths.oneTime
  have hfRe : Integrable (fun x => (star (u (x Paths.zeroTime)) *
      u (x Paths.oneTime)).re) (freeLaw p t) := hf.re
  have hmRe : Integrable (fun x => (star (u (x Paths.zeroTime)) * shiftedMultiplier p t x *
      u (x Paths.oneTime)).re) (freeLaw p t) := hm.re
  let D0 := fun x : Path p =>
    ‖u (x Paths.zeroTime)‖ ^ 2 + ‖u (x Paths.oneTime)‖ ^ 2 -
      2 * (star (u (x Paths.zeroTime)) * u (x Paths.oneTime)).re
  let D1 := fun x : Path p =>
    ‖u (x Paths.zeroTime)‖ ^ 2 + ‖u (x Paths.oneTime)‖ ^ 2 -
      2 * (star (u (x Paths.zeroTime)) * shiftedMultiplier p t x * u (x Paths.oneTime)).re
  have hD0 : Integrable D0 (freeLaw p t) := (h0.add h1).sub (hfRe.const_mul 2)
  have hD1 : Integrable D1 (freeLaw p t) := (h0.add h1).sub (hmRe.const_mul 2)
  have hcompare : ∀ x, D0 x ≤ 4 * D1 x + 2 * A x := path_reflection_bound p hp ht u
  have hi := integral_mono hD0 ((hD1.const_mul 4).add (hA.const_mul 2)) hcompare
  have hF : (∫ x, (star (u (x Paths.zeroTime)) * u (x Paths.oneTime)).re ∂freeLaw p t) =
      (inner ℂ u (transition (freeProblem p) t u)).re := by
    rw [freeTransition_eq p ht]
    change (∫ x : Path p, (star (u (x Paths.zeroTime)) * u (x Paths.oneTime)).re ∂freeLaw p t) =
      (inner ℂ u (freeOperator p t u)).re
    rw [(freeOperator_pairing p t u u).2]
    simpa only [RCLike.re_to_complex] using integral_re hf
  have hM : (∫ x, (star (u (x Paths.zeroTime)) * shiftedMultiplier p t x *
      u (x Paths.oneTime)).re ∂freeLaw p t) = (inner ℂ u (shiftedTransition p t u)).re := by
    rw [hem]
    simpa only [RCLike.re_to_complex] using integral_re hm
  have hD0eq : (∫ x, D0 x ∂freeLaw p t) = 2 * heatDefect p t u := by
    dsimp only [D0]
    have hsub := integral_sub (h0.add h1) (hfRe.const_mul 2)
    simp only [Pi.add_apply] at hsub
    rw [hsub]
    have hadd := integral_add h0 h1
    rw [hadd, integral_const_mul, endpoint_sq_integral, endpoint_sq_integral, hF]
    dsimp only [heatDefect]
    ring
  have hD1eq : (∫ x, D1 x ∂freeLaw p t) = 2 * magneticDefect p t u := by
    dsimp only [D1]
    have hsub := integral_sub (h0.add h1) (hmRe.const_mul 2)
    simp only [Pi.add_apply] at hsub
    rw [hsub]
    have hadd := integral_add h0 h1
    rw [hadd, integral_const_mul, endpoint_sq_integral, endpoint_sq_integral, hM]
    dsimp only [magneticDefect]
    ring
  change (∫ x, D0 x ∂freeLaw p t) ≤ ∫ x, 4 * D1 x + 2 * A x ∂freeLaw p t at hi
  rw [integral_add (hD1.const_mul 4) (hA.const_mul 2),
    integral_const_mul, integral_const_mul, hD0eq, hD1eq] at hi
  change heatDefect p t u ≤ 4 * magneticDefect p t u + ∫ x, A x ∂freeLaw p t
  linarith

theorem phaseReflection_of_survivingMoment
    (hphase : N13SurvivingPhaseMomentStatement) : N13PhaseReflectionStatement := by
  intro h7 h8 p hp
  obtain ⟨C, hC, hmoment⟩ := hphase h7 h8 p hp.1
  refine ⟨C, hC, ?_⟩
  intro n u t ht ht1
  obtain ⟨hA, hbound⟩ := hmoment n u t ht ht1
  have h := heatDefect_le_phaseIntegral h8 (bufferedProblem p n)
    (buffered_valid p hp.1 n) ht.le u hA
  change heatDefect p t u ≤ 4 * magneticDefect (bufferedProblem p n) t u + _ at h
  exact h.trans (add_le_add le_rfl hbound)

end SFLean.Full.W.MGX052
