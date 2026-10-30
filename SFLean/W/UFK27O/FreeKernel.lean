module

public import SFLean.W.UFK27O.CircleFourier

@[expose] public section

/-! The free periodic Gaussian kernel is diagonal in the character basis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK27O

open Operators Contrib.BHYP UFK10S

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)

/-- The frequency of a character for the diagonal rates. -/
def charFreq (κ : ι → ℝ) (k : ι → ℤ) : ℝ :=
  ∑ i, κ i * (2 * Real.pi * k i / L.val) ^ 2

omit [DecidableEq ι] in
theorem charFreq_nonneg (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (k : ι → ℤ) :
    0 ≤ charFreq ι L κ k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hκ i).le (sq_nonneg _)

/-- The free eigenvalue of a character. -/
def freeEigen (κ : ι → ℝ) (t : ℝ) (k : ι → ℤ) : ℝ := Real.exp (-t * charFreq ι L κ k)

omit [DecidableEq ι] in
theorem freeKernel_character (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (x : Periodic ι L) (m : ι → ℤ) :
    (∫ y, (freePeriodicKernel ι L κ t x y : ℂ) * UFK29.character ι L m y ∂periodicLaw ι L) =
      (freeEigen ι L κ t.val m : ℂ) * UFK29.character ι L m x := by
  letI : IsFiniteMeasure (circleLaw L) := UFK10S.circleLaw_finite L
  have hpt (y : Periodic ι L) : (freePeriodicKernel ι L κ t x y : ℂ) * UFK29.character ι L m y =
      ∏ i, ((circleGaussian L (κ i * t.val) (x i) (y i)).toReal : ℂ) * fourier (m i) (y i) := by
    simp only [freePeriodicKernel, UFK29.character, Complex.ofReal_prod,
      Finset.prod_mul_distrib]
  simp_rw [hpt]
  unfold periodicLaw
  rw [integral_fintype_prod_eq_prod (fun i y =>
    ((circleGaussian L (κ i * t.val) (x i) y).toReal : ℂ) * fourier (m i) y)]
  simp_rw [circleGaussian_fourier L _ (mul_pos (hκ _) t.property)]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  unfold freeEigen charFreq
  congr 2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem freeKernel_normChar (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (x : Periodic ι L) (m : ι → ℤ) :
    (∫ y, (freePeriodicKernel ι L κ t x y : ℂ) * normChar ι L m y ∂periodicLaw ι L) =
      (freeEigen ι L κ t.val m : ℂ) * normChar ι L m x := by
  have he (y : Periodic ι L) : (freePeriodicKernel ι L κ t x y : ℂ) * normChar ι L m y =
      (charNorm ι L : ℂ) * ((freePeriodicKernel ι L κ t x y : ℂ) * UFK29.character ι L m y) := by
    simp only [normChar]
    ring
  simp_rw [he]
  rw [integral_const_mul, freeKernel_character ι L κ hκ t x m]
  simp only [normChar]
  ring

/-- The real free kernel, as a complex kernel. -/
def freeKernelC (κ : ι → ℝ) (t : Defs.Paths.Duration) (x y : Periodic ι L) : ℂ :=
  (freePeriodicKernel ι L κ t x y : ℂ)

omit [DecidableEq ι] in
theorem measurable_freeKernelC (κ : ι → ℝ) (t : Defs.Paths.Duration) :
    Measurable (fun z : Periodic ι L × Periodic ι L => freeKernelC ι L κ t z.1 z.2) :=
  Complex.measurable_ofReal.comp (measurable_freePeriodicKernel ι L κ t)

theorem freePair_integrable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (f g : PeriodicL2 ι L) :
    Integrable (kernelPair (periodicLaw ι L) (freeKernelC ι L κ t) f g)
      ((periodicLaw ι L).prod (periodicLaw ι L)) := by
  letI := HFKA06.periodicLaw_finite ι L
  obtain ⟨C, _, hb⟩ := freePeriodicKernel_bound ι L κ hκ t
  have hi : Integrable (fun z : Periodic ι L × Periodic ι L =>
      C * (‖g z.1‖ * ‖f z.2‖)) ((periodicLaw ι L).prod (periodicLaw ι L)) :=
    (((Lp.memLp g).integrable (by norm_num)).norm.mul_prod
      ((Lp.memLp f).integrable (by norm_num)).norm).const_mul C
  refine hi.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact ((Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).mul
      (measurable_freeKernelC ι L κ t)).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd) |>.aestronglyMeasurable
  · rw [kernelPair, norm_mul, norm_mul, norm_star]
    have hk : ‖freeKernelC ι L κ t z.1 z.2‖ ≤ C := by
      rw [freeKernelC, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (freePeriodicKernel_nonneg ι L κ t _ _)]
      exact hb _ _
    calc
      _ ≤ ‖g z.1‖ * C * ‖f z.2‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (norm_nonneg _))
          (norm_nonneg _)
      _ = _ := by ring

/-- The free kernel action on an L² function. -/
def freeAction (κ : ι → ℝ) (t : Defs.Paths.Duration) (f : PeriodicL2 ι L)
    (x : Periodic ι L) : ℂ :=
  ∫ y, freeKernelC ι L κ t x y * f y ∂periodicLaw ι L

theorem freeAction_memLp (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (f : PeriodicL2 ι L) : MemLp (freeAction ι L κ t f) 2 (periodicLaw ι L) := by
  letI := HFKA06.periodicLaw_finite ι L
  obtain ⟨C, _, hC⟩ := freePeriodicKernel_bound ι L κ hκ t
  have hmeas : Measurable (freeAction ι L κ t f) :=
    ((measurable_freeKernelC ι L κ t).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable
        |>.integral_prod_right' |>.measurable
  refine MemLp.of_bound hmeas.aestronglyMeasurable
    (C * ∫ y, ‖f y‖ ∂periodicLaw ι L) (ae_of_all _ fun x => ?_)
  dsimp only [freeAction]
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le
    (((Lp.memLp f).integrable (by norm_num)).norm.const_mul C)
  exact ae_of_all _ fun y => by
    rw [norm_mul, freeKernelC, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (freePeriodicKernel_nonneg ι L κ t _ _)]
    exact mul_le_mul_of_nonneg_right (hC x y) (norm_nonneg _)

def freeVec (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (f : PeriodicL2 ι L) : PeriodicL2 ι L :=
  (freeAction_memLp ι L κ hκ t f).toLp _

theorem inner_freeVec (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (f v : PeriodicL2 ι L) :
    inner ℂ v (freeVec ι L κ hκ t f) =
      ∫ z, kernelPair (periodicLaw ι L) (freeKernelC ι L κ t) f v z
        ∂((periodicLaw ι L).prod (periodicLaw ι L)) := by
  letI := HFKA06.periodicLaw_finite ι L
  rw [L2.inner_def, integral_prod _ (freePair_integrable ι L κ hκ t f v)]
  apply integral_congr_ae
  filter_upwards [(freeAction_memLp ι L κ hκ t f).coeFn_toLp] with x hx
  change inner ℂ (v x) (((freeAction_memLp ι L κ hκ t f).toLp _ : PeriodicL2 ι L) x) = _
  rw [hx, RCLike.inner_apply, starRingEnd_apply]
  dsimp only [freeAction]
  rw [mul_comm, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by simp only [kernelPair]; ring

theorem inner_charVec_freeVec (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (k : ι → ℤ) (g : PeriodicL2 ι L) :
    inner ℂ (charVec ι L k) (freeVec ι L κ hκ t g) =
      (freeEigen ι L κ t.val k : ℂ) * inner ℂ (charVec ι L k) g := by
  letI := HFKA06.periodicLaw_finite ι L
  rw [inner_freeVec, integral_prod_symm _ (freePair_integrable ι L κ hκ t g (charVec ι L k)),
    inner_charVec, ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only [kernelPair]
  have hc : (∫ x, star ((charVec ι L k) x) * freeKernelC ι L κ t x y * g y ∂periodicLaw ι L) =
      star (∫ x, freeKernelC ι L κ t y x * normChar ι L k x ∂periodicLaw ι L) * g y := by
    rw [integral_mul_const, ← starRingEnd_apply, ← integral_conj]
    congr 1
    apply integral_congr_ae
    filter_upwards [(normChar_memLp ι L k).coeFn_toLp] with x hx
    change star (((normChar_memLp ι L k).toLp _ : PeriodicL2 ι L) x) * _ = _
    rw [hx, freeKernelC, freeKernelC, freePeriodicKernel_symm ι L κ t x y, map_mul,
      Complex.conj_ofReal, starRingEnd_apply]
    ring
  rw [hc]
  have he := freeKernel_normChar ι L κ hκ t y k
  simp only [freeKernelC] at he ⊢
  rw [he]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- Parseval's identity for the free deficit. -/
theorem free_deficit_hasSum (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (g : PeriodicL2 ι L) :
    HasSum (fun k => (1 - freeEigen ι L κ t.val k) * ‖inner ℂ (charVec ι L k) g‖ ^ 2)
      (‖g‖ ^ 2 - (inner ℂ g (freeVec ι L κ hκ t g)).re) := by
  let b := charBasis ι L
  have hb (k : ι → ℤ) : b k = charVec ι L k := charBasis_apply ι L k
  have h1 := b.hasSum_inner_mul_inner g g
  have h2 := b.hasSum_inner_mul_inner g (freeVec ι L κ hκ t g)
  have hsq (k : ι → ℤ) : inner ℂ g (b k) * inner ℂ (b k) g =
      ((‖inner ℂ (charVec ι L k) g‖ ^ 2 : ℝ) : ℂ) := by
    rw [hb, ← inner_conj_symm g (charVec ι L k), Complex.conj_mul']
    push_cast
    ring
  have h1' : HasSum (fun k => ‖inner ℂ (charVec ι L k) g‖ ^ 2) (‖g‖ ^ 2) := by
    have hr := Complex.hasSum_re h1
    have hn : (inner ℂ g g).re = ‖g‖ ^ 2 := by
      simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) g)
    simp_rw [hsq, Complex.ofReal_re] at hr
    rwa [hn] at hr
  have h2' : HasSum (fun k => freeEigen ι L κ t.val k * ‖inner ℂ (charVec ι L k) g‖ ^ 2)
      (inner ℂ g (freeVec ι L κ hκ t g)).re := by
    have hr := Complex.hasSum_re h2
    have he (k : ι → ℤ) : inner ℂ g (b k) * inner ℂ (b k) (freeVec ι L κ hκ t g) =
        ((freeEigen ι L κ t.val k * ‖inner ℂ (charVec ι L k) g‖ ^ 2 : ℝ) : ℂ) := by
      rw [show inner ℂ (b k) (freeVec ι L κ hκ t g) =
          (freeEigen ι L κ t.val k : ℂ) * inner ℂ (b k) g by
        rw [hb]; exact inner_charVec_freeVec ι L κ hκ t k g]
      rw [mul_left_comm, hsq]
      push_cast
      ring
    simp_rw [he, Complex.ofReal_re] at hr
    exact hr
  convert h1'.sub h2' using 1
  funext k
  ring

end SFLean.Full.W.UFK27O
