module

public import SFLean.W.RESID216.KernelBounds

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID216
open SFLean.Full.Thermal.Energy

/-- A bounded L² sequence converging almost everywhere converges against every L² test. -/
theorem integral_mul_tendsto_of_square_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : ℕ → X → ℂ} {g h : X → ℂ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (hbound : ∀ n, (∫ x, ‖f n x‖ ^ 2 ∂μ) ≤ 1)
    (hgbound : (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, h x * f n x ∂μ) atTop (𝓝 (∫ x, h x * g x ∂μ)) := by
  have hs (n : ℕ) : Integrable (fun x => ‖f n x - g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm ((hf n).sub hg).aestronglyMeasurable).mp
      ((hf n).sub hg)
  have hsq (n : ℕ) : (∫ x, ‖f n x - g x‖ ^ 2 ∂μ) ≤ 4 := by
    have hi := ((memLp_two_iff_integrable_sq_norm (hf n).aestronglyMeasurable).mp (hf n))
    have hj := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    calc
      _ ≤ ∫ x, 2 * ‖f n x‖ ^ 2 + 2 * ‖g x‖ ^ 2 ∂μ := by
        apply integral_mono (hs n) ((hi.const_mul 2).add (hj.const_mul 2))
        intro x
        dsimp only [Pi.add_apply]
        have hd := norm_sub_le (f n x) (g x)
        have hd2 := mul_self_le_mul_self (norm_nonneg (f n x - g x)) hd
        nlinarith [norm_nonneg (f n x - g x), sq_nonneg (‖f n x‖ - ‖g x‖)]
      _ = 2 * (∫ x, ‖f n x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
        rw [integral_add (hi.const_mul 2) (hj.const_mul 2), integral_const_mul,
          integral_const_mul]
      _ ≤ 4 := by linarith [hbound n]
  have hhi : Integrable (fun x => ‖h x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let t := ε / 8
  have ht : 0 < t := by dsimp [t]; positivity
  -- Young's inequality bounds the excess above t times the squared difference
  -- by this integrable truncation, whose pointwise limit is zero.
  let R (n : ℕ) (x : X) := min (‖h x * (f n x - g x)‖) (‖h x‖ ^ 2 / (4 * t))
  have hRi (n : ℕ) : Integrable (R n) μ := by
    apply (hhi.div_const (4 * t)).mono' ?_ ?_
    · exact ((hh.aestronglyMeasurable.mul ((hf n).sub hg).aestronglyMeasurable).norm.aemeasurable.min
        (hhi.div_const (4 * t)).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · exact Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ R n x by dsimp [R]; positivity)]
        exact min_le_right _ _)
  have hR : Tendsto (fun n => ∫ x, R n x ∂μ) atTop (𝓝 0) := by
    have hhlim : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (𝓝 0) := by
      filter_upwards [hlim] with x hx
      have hz := ((hx.sub_const (g x)).const_mul (h x)).norm
      have hpos : 0 ≤ ‖h x‖ ^ 2 / (4 * t) := by positivity
      have hz' : Tendsto (fun n => ‖h x * (f n x - g x)‖) atTop (𝓝 0) := by
        simpa only [sub_self, mul_zero, norm_zero] using hz
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz'
        (fun n => le_min (norm_nonneg _) hpos) (fun n => min_le_left _ _)
    simpa using tendsto_integral_of_dominated_convergence
      (fun x => ‖h x‖ ^ 2 / (4 * t))
      (fun n => (hRi n).aestronglyMeasurable) (hhi.div_const (4 * t))
      (fun n => Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ R n x by dsimp [R]; positivity)]
        exact min_le_right _ _)) hhlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hR (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hprod : Integrable (fun x => h x * (f n x - g x)) μ :=
    hh.integrable_mul ((hf n).sub hg)
  have hmajor : ∀ x, ‖h x * (f n x - g x)‖ ≤ t * ‖f n x - g x‖ ^ 2 + R n x := by
    intro x
    suffices hb : ‖h x * (f n x - g x)‖ - t * ‖f n x - g x‖ ^ 2 ≤ R n x by linarith
    dsimp only [R]
    rw [le_min_iff, norm_mul]
    constructor
    · nlinarith [sq_nonneg ‖f n x - g x‖]
    · apply (le_div_iff₀ (by positivity : 0 < 4 * t)).mpr
      nlinarith [sq_nonneg (2 * t * ‖f n x - g x‖ - ‖h x‖)]
  have hest : ‖∫ x, h x * (f n x - g x) ∂μ‖ ≤ 4 * t + ∫ x, R n x ∂μ := by
    calc
      _ ≤ ∫ x, ‖h x * (f n x - g x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, t * ‖f n x - g x‖ ^ 2 + R n x ∂μ :=
        integral_mono hprod.norm (((hs n).const_mul t).add (hRi n)) hmajor
      _ = t * (∫ x, ‖f n x - g x‖ ^ 2 ∂μ) + ∫ x, R n x ∂μ := by
        rw [integral_add ((hs n).const_mul t) (hRi n), integral_const_mul]
      _ ≤ _ := by nlinarith [hsq n]
  rw [dist_eq_norm, ← integral_sub (f := fun x => h x * f n x) (g := fun x => h x * g x)
    (hh.integrable_mul (hf n)) (hh.integrable_mul hg)]
  have heq : (fun x => h x * f n x - h x * g x) = (fun x => h x * (f n x - g x)) := by
    ext x; ring
  rw [heq]
  have hb := hN n hn
  rw [dist_zero_right, Real.norm_eq_abs] at hb
  have hb' := lt_of_le_of_lt (le_abs_self (∫ x, R n x ∂μ)) hb
  dsimp [t] at hest
  linarith

theorem stateOperator_pair_tendsto {g : Geometry} {j : ℕ} {σ : State g j}
    {σs : ℕ → State g j} (hσ : spectralStateValid σ)
    (hs : ∀ n, spectralStateValid (σs n))
    (hlim : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      Tendsto (fun n => stateKernel (σs n) X Y) atTop (𝓝 (stateKernel σ X Y)))
    (u v : Scalar g j) :
    Tendsto (fun n => inner ℂ u (THX002.stateOperator (σs n) v)) atTop
      (𝓝 (inner ℂ u (THX002.stateOperator σ v))) := by
  have := THX002.configLaw_sigmaFinite g j
  let μ := (configLaw g j).prod (configLaw g j)
  let h (Z : Config j × Config j) := star (u Z.1) * v Z.2
  have hh : MemLp h 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm ?_).mpr
    · convert (THX002.scalar_norm_sq_integrable u).mul_prod
        (THX002.scalar_norm_sq_integrable v) using 1
      ext Z
      simp only [h, norm_mul, norm_star, mul_pow]
    · exact ((continuous_star.measurable.comp
        ((Lp.stronglyMeasurable u).measurable.comp measurable_fst)).mul
        ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)).aestronglyMeasurable
  have hprod : ∀ᵐ Z ∂μ, Tendsto (fun n => stateKernel (σs n) Z.1 Z.2) atTop
      (𝓝 (stateKernel σ Z.1 Z.2)) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun
      (fun n => THX002.stateKernel_measurable (σs n))
      (THX002.stateKernel_measurable σ))).mpr hlim
  have hc := integral_mul_tendsto_of_square_bound
    (fun n => (stateKernel_square_bound (hs n)).1) (stateKernel_square_bound hσ).1 hh
    (fun n => (stateKernel_square_bound (hs n)).2) (stateKernel_square_bound hσ).2 hprod
  have hid (τ : State g j) (hτ : spectralStateValid τ) :
      (∫ Z, h Z * stateKernel τ Z.1 Z.2 ∂μ) = inner ℂ u (THX002.stateOperator τ v) := by
    rw [THX002.stateOperator_pair hτ, THX002.statePair_kernel_integral hτ]
    apply integral_congr_ae
    exact Eventually.of_forall (fun Z => by dsimp [h]; ring)
  rw [← hid σ hσ]
  exact hc.congr' (Eventually.of_forall (fun n => hid (σs n) (hs n)))

end SFLean.Full.W.RESID216
