module

public import SFLean.Full.Contrib.CC01.Rot.Continuity

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

theorem generator_of_gaussian (hgauss : N12GaussianTaylorStatement) : N12GeneratorStatement :=
  assemble_generator algebra MGX014.N3ConvergenceStatement_holds
    MGX019.N7FreeMomentStatement_holds MGX020.N7EndpointOrthogonalityStatement_holds
    construction MGX046.N12ExitTailStatement_holds MGX047.N12PhaseRemainderStatement_holds
    hgauss MGX049.N12KillRemovalStatement_holds

theorem zeroPotential_valid (p : Problem) (hp : Valid p) : Regular (withPotential p 0) := by
  refine ⟨MGX084.valid_withPotential p hp 0 continuous_const ?_, continuous_const⟩
  intro X
  simpa only [Pi.zero_apply, abs_zero] using hp.2.2.2.2.1

def zeroTransition (p : Problem) (t : ℝ) : Hilbert p →L[ℂ] Hilbert p :=
  transition (withPotential p 0) t

theorem zero_multiplier (p : Problem) (t : ℝ) (x : Path p) :
    multiplier (withPotential p 0) t x = (survival p).indicator
      (fun y => Complex.exp (-Complex.I * (inner ℝ p.field (pathArea p y) : ℂ))) x := by
  change (survival p).indicator (fun y : Path p => Complex.exp
    (-Complex.I * (inner ℝ p.field (pathArea p y) : ℂ) -
      ((t * ∫ _s : Paths.Time, (0 : ℝ) ∂timeLaw : ℝ) : ℂ))) x = _
  simp only [integral_zero, mul_zero, Complex.ofReal_zero, sub_zero]

theorem multiplier_difference_bound (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t)
    (hsmall : p.bound * t ≤ 1) (x : Path p) :
    ‖multiplier p t x - multiplier (withPotential p 0) t x‖ ≤ 2 * p.bound * t := by
  classical
  by_cases hx : x ∈ survival p
  · have hV := MGX084.potentialIntegral_bound p hp t ht x
    have hexp : ‖Complex.exp (-(potentialIntegral p t x : ℂ)) - 1‖ ≤ 2 * p.bound * t := by
      have hn : ‖-(potentialIntegral p t x : ℂ)‖ ≤ p.bound * t := by
        simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs] using hV
      exact (Complex.norm_exp_sub_one_le (hn.trans hsmall)).trans (by linarith)
    have he : multiplier p t x - multiplier (withPotential p 0) t x =
        Complex.exp (-Complex.I * (inner ℝ p.field (pathArea p x) : ℂ)) *
          (Complex.exp (-(potentialIntegral p t x : ℂ)) - 1) := by
      rw [zero_multiplier]
      simp only [multiplier, indicator_of_mem hx, sub_eq_add_neg, Complex.exp_add]
      ring
    rw [he, norm_mul]
    have hu : ‖Complex.exp (-Complex.I * (inner ℝ p.field (pathArea p x) : ℂ))‖ = 1 := by
      simp [Complex.norm_exp]
    rw [hu, one_mul]
    exact hexp
  · rw [zero_multiplier]
    simp only [multiplier, indicator_of_notMem hx, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hp.2.2.2.2.1) ht

set_option maxHeartbeats 800000 in
theorem transition_difference_bound (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t)
    (hsmall : p.bound * t ≤ 1) (f : Hilbert p) :
    ‖transition p t f - zeroTransition p t f‖ ≤ (2 * p.bound * t) * ‖f‖ := by
  let p0 := withPotential p 0
  have hp0 := (zeroPotential_valid p hp).1
  let F := MGX084.weightedPath construction p hp t ht f
  let G : Lp ℂ 2 (freeLaw p t) := MGX084.weightedPath construction p0 hp0 t ht f
  let E := MGX084.endpointPull p t Paths.oneTime f
  let B := (MGX084.endpointPull p t Paths.zeroTime).adjoint
  have hGa : (G : Path p → ℂ) =ᵐ[freeLaw p t]
      (fun x => multiplier p0 t x * f (x Paths.oneTime)) :=
    MGX084.weightedPath_ae construction p0 hp0 t ht f
  have hFG : ‖F - G‖ ≤ (2 * p.bound * t) * ‖E‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub F G, MGX084.weightedPath_ae construction p hp t ht f,
      hGa,
      MGX084.endpointPull_ae p t Paths.oneTime f] with x hsub hF hG hE
    change ‖(F - G) x‖ ≤ (2 * p.bound * t) * ‖E x‖
    rw [hsub, Pi.sub_apply, hF, hG, hE, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (multiplier_difference_bound p hp t ht hsmall x) (norm_nonneg _)
  have hE : ‖E‖ = ‖f‖ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ (MGX084.endpoint_preserving p t Paths.oneTime)).norm_map f
  have hB : ‖B‖ ≤ 1 := by
    change ‖(MGX084.endpointPull p t Paths.zeroTime).adjoint‖ ≤ 1
    rw [ContinuousLinearMap.adjoint.norm_map]
    apply (MGX084.endpointPull p t Paths.zeroTime).opNorm_le_bound zero_le_one
    intro u
    rw [one_mul]
    exact le_of_eq ((Lp.compMeasurePreservingₗᵢ ℂ _
      (MGX084.endpoint_preserving p t Paths.zeroTime)).norm_map u)
  have hF0 : transition p t f = B F := MGX084.transition_factor construction p hp t ht f
  have hG0 : zeroTransition p t f = B G := MGX084.transition_factor construction p0 hp0 t ht f
  rw [hF0, hG0, ← map_sub]
  calc
    _ ≤ ‖B‖ * ‖F - G‖ := B.le_opNorm _
    _ ≤ ‖F - G‖ := by nlinarith [norm_nonneg (F - G)]
    _ ≤ _ := by simpa only [hE] using hFG

theorem tests_at_zero_of_gaussian (hgauss : N12GaussianTaylorStatement) : TestAtZeroStatement := by
  intro p hp f hf
  let p0 := withPotential p 0
  have hp0 := zeroPotential_valid p hp
  let u := Operators.scalar (testJet p f)
  have hzero : Tendsto (fun t : ℝ => zeroTransition p t u) (𝓝[>] 0) (𝓝 u) :=
    generator_test_zero p0 (generator_of_gaussian hgauss p0 hp0) hf
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, p.bound * t ≤ 1 := by
    have hc : Continuous (fun t : ℝ => p.bound * t) := by fun_prop
    have hh : Tendsto (fun t : ℝ => p.bound * t) (𝓝[>] 0) (𝓝 (p.bound * 0)) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hh.eventually (Iic_mem_nhds (show p.bound * (0 : ℝ) < 1 by simp))
  have hb : Tendsto (fun t : ℝ => (2 * p.bound * t) * ‖u‖) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => (2 * p.bound * t) * ‖u‖) := by fun_prop
    simpa only [mul_zero, zero_mul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hn : Tendsto (fun t : ℝ => ‖transition p t u - zeroTransition p t u‖) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) _ hb
    filter_upwards [hsmall, eventually_mem_nhdsWithin] with t hts ht
    exact transition_difference_bound p hp t (le_of_lt (show 0 < t from ht)) hts u
  have hd : Tendsto (fun t : ℝ => transition p t u - zeroTransition p t u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hn
  simpa only [sub_add_cancel, zero_add] using hd.add hzero

theorem continuity_of_gaussian (hgauss : N12GaussianTaylorStatement) : N11ContinuityStatement :=
  continuity_of_tests (tests_at_zero_of_gaussian hgauss)

end SFLean.Full.Contrib.CC01.Rot
