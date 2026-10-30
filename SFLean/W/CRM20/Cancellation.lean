module

public import SFLean.W.CRM20.Regularity
public import SFLean.Full.Contrib.ARM1801.Residuals
public import SFLean.W.ARM18.Measure
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.CRM20

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ARM1801
open SFLean.Full.W.ARM1801 (directionVector cons_line_lipschitz cons_line_hasDerivAt)

theorem multiplier_derivative_memLp {g : Geometry} {r : ℝ}
    {w : Orbital} {j : ℕ} (X : Config j) (p : Direction (j+1))
    (hi : Integrable (fun y =>
      ‖derivative (j+1) (insertionMultiplier g r w) p (Fin.cons y X)‖^2)
      (pointLaw g)) :
    MemLp (fun y => derivative (j+1) (insertionMultiplier g r w) p
      (Fin.cons y X)) 2 (pointLaw g) := by
  apply (memLp_two_iff_integrable_sq_norm ?_).mpr hi
  exact ((measurable_fderiv_apply_const ℝ (insertionMultiplier g r w)
    (Pi.single p.1 (Pi.single p.2 1))).comp
      (continuous_id.finCons continuous_const).measurable).aestronglyMeasurable

theorem multiplier_cross_integrable {g : Geometry} {r : ℝ}
    {w : Orbital} {j : ℕ} (hw : orbitalValid g w) (X : Config j)
    (p : Direction (j+1))
    (hi : Integrable (fun y =>
      ‖derivative (j+1) (insertionMultiplier g r w) p (Fin.cons y X)‖^2)
      (pointLaw g)) :
    Integrable (fun y => (normalizedOrbital g r w X y : ℂ) *
      derivative (j+1) (insertionMultiplier g r w) p (Fin.cons y X))
      (pointLaw g) := by
  have hm : MemLp (fun y => normalizedOrbital g r w X y) 2
      (pointLaw g) := by
    apply (memLp_two_iff_integrable_sq ?_).mpr
      (SFLean.Full.W.THW036.normalizedOrbital_sq_integrable g r w hw X)
    exact (((SFLean.Full.W.THW036.continuous_normalizedOrbital g r w hw).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  exact hm.ofReal.integrable_mul (multiplier_derivative_memLp X p hi)

theorem multiplier_square_lipschitz {g : Geometry} {r : ℝ}
    {w : Orbital} {j : ℕ} (hw : orbitalValid g w) {K : ℝ≥0}
    (hK : LipschitzWith K (insertionMultiplier (j := j) g r w)) :
    ∃ B : ℝ≥0, LipschitzWith B (fun Y : Config (j+1) =>
      insertionMultiplier g r w Y * insertionMultiplier g r w Y) := by
  let M : ℝ≥0 := ⟨2 * Real.sqrt w.bound, by positivity⟩
  have hb (Y : Config (j+1)) : ‖insertionMultiplier g r w Y‖ ≤ M := by
    have hn := SFLean.Full.W.THW036.normalizedOrbital_sq_le g r w
      (Fin.tail Y) (Y 0)
    have hwbound := hw.2.2.2.2.2.1 (Y 0)
    have hroot := Real.sq_sqrt hw.2.2.2.2.1
    have hsq : ‖insertionMultiplier g r w Y‖^2 ≤ (M : ℝ)^2 := by
      simp only [insertionMultiplier, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      change _ ≤ (2 * Real.sqrt w.bound)^2
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) M.coe_nonneg).mp hsq
  refine ⟨2 * M * K, LipschitzWith.of_dist_le_mul ?_⟩
  intro Y Z
  rw [dist_eq_norm]
  calc
    _ = ‖(insertionMultiplier g r w Y - insertionMultiplier g r w Z) *
        (insertionMultiplier g r w Y + insertionMultiplier g r w Z)‖ := by
      congr 1
      ring
    _ ≤ ((K : ℝ) * dist Y Z) * ((M : ℝ) + M) := by
      rw [norm_mul]
      exact mul_le_mul (hK.norm_sub_le Y Z)
        ((norm_add_le _ _).trans (add_le_add (hb Y) (hb Z))) (norm_nonneg _)
        (mul_nonneg K.coe_nonneg dist_nonneg)
    _ = _ := by push_cast; ring

theorem normalized_fiber_cancellation {g : Geometry} {r : ℝ}
    {w : Orbital} {j : ℕ} (hw : orbitalValid g w) {K : ℝ≥0}
    (hK : LipschitzWith K (insertionMultiplier (j := j) g r w))
    (X : Config j) (hm : 3/4 ≤ fiberMass g r w X)
    (hdf : ∀ᵐ y ∂pointLaw g, DifferentiableAt ℝ
      (insertionMultiplier g r w) (Fin.cons y X))
    (hi : ∀ p : Direction (j+1), Integrable (fun y =>
      ‖derivative (j+1) (insertionMultiplier g r w) p (Fin.cons y X)‖^2)
      (pointLaw g)) (q : Direction j) :
    (∫ y, (normalizedOrbital g r w X y : ℂ) *
      derivative (j+1) (insertionMultiplier g r w) (q.1.succ,q.2)
        (Fin.cons y X) ∂pointLaw g) = 0 := by
  let T : ℝ → Config j := fun t => X + t • directionVector q
  let F : ℝ → Point → ℂ := fun t y =>
    insertionMultiplier g r w (Fin.cons y (T t)) *
      insertionMultiplier g r w (Fin.cons y (T t))
  let cross : Point → ℂ := fun y => (normalizedOrbital g r w X y : ℂ) *
    derivative (j+1) (insertionMultiplier g r w) (q.1.succ,q.2) (Fin.cons y X)
  have hFeq (t : ℝ) : F t = fun y =>
      ((normalizedOrbital g r w (T t) y ^ 2 : ℝ) : ℂ) := by
    funext y
    simp [F, insertionMultiplier, pow_two]
  have hcross : Integrable cross (pointLaw g) :=
    multiplier_cross_integrable hw X (q.1.succ,q.2) (hi _)
  obtain ⟨B, hB⟩ := multiplier_square_lipschitz hw hK
  have hFl (y : Point) : LipschitzWith B (fun t => F t y) := by
    simpa only [mul_one, Function.comp_def] using hB.comp (cons_line_lipschitz X y q)
  have hFd : ∀ᵐ y ∂pointLaw g,
      HasDerivAt (fun t => F t y) ((2 : ℂ) * cross y) 0 := by
    filter_upwards [hdf] with y hy
    have he : HasDerivAt (fun t => insertionMultiplier g r w (Fin.cons y (T t)))
        (derivative (j+1) (insertionMultiplier g r w) (q.1.succ,q.2)
          (Fin.cons y X)) 0 := by
      have hy' : HasFDerivAt (insertionMultiplier g r w)
          (fderiv ℝ (insertionMultiplier g r w) (Fin.cons y X))
          (Fin.cons y (X + (0 : ℝ) • directionVector q)) := by
        simpa using hy.hasFDerivAt
      convert! hy'.comp_hasDerivAt 0 (cons_line_hasDerivAt X y q) using 1
    convert he.mul he using 1
    simp only [T, zero_smul, add_zero, insertionMultiplier, Fin.tail_cons, Fin.cons_zero, cross]
    ring
  have hFc (t : ℝ) : Continuous (F t) := by
    have hcons : Continuous (fun y : Point => (Fin.cons y (T t) : Config (j+1))) := by
      apply continuous_pi
      intro i
      exact Fin.cases continuous_id (fun _ => continuous_const) i
    exact (hK.continuous.comp hcons).mul (hK.continuous.comp hcons)
  have hFi : Integrable (F 0) (pointLaw g) := by
    rw [hFeq]
    convert! (SFLean.Full.W.THW036.normalizedOrbital_sq_integrable
      g r w hw X).ofReal (𝕜 := ℂ) using 1
    simp [T]
  let bound : Point → ℝ := (tsupport w.value).indicator (fun _ => (B : ℝ))
  have hb : Integrable bound (pointLaw g) := by
    rw [integrable_indicator_iff (isClosed_tsupport _).measurableSet]
    exact integrableOn_const (orbital_support_finite hw)
  have hFb : ∀ y, LipschitzWith (Real.nnabs (bound y)) (fun t => F t y) := by
    intro y
    by_cases hy : y ∈ tsupport w.value
    · have hbY : Real.nnabs (bound y) = B := by
        apply NNReal.coe_injective
        simp [bound, hy]
      rw [hbY]
      exact hFl y
    · have hz : (fun t => F t y) = fun _ => 0 := by
        funext t
        simp [F, insertionMultiplier, normalizedOrbital, rawOrbital,
          image_eq_zero_of_notMem_tsupport hy]
      rw [hz]
      exact (LipschitzWith.const (0 : ℂ)).weaken (by exact bot_le)
  have hder := (hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := pointLaw g) (F := F) (F' := fun y => (2 : ℂ) * cross y)
    (bound := bound) (s := univ) (x₀ := 0) (by simp)
    (Eventually.of_forall fun t => (hFc t).aestronglyMeasurable) hFi
    (hcross.const_mul 2).aestronglyMeasurable
    (Eventually.of_forall fun y => by simpa using hFb y)
    hb hFd).2
  have hTm : Continuous (fun t => fiberMass g r w (T t)) :=
    (SFLean.Full.W.THW036.continuous_fiberMass g r w hw).comp
      (by dsimp [T]; fun_prop)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 1/4 < fiberMass g r w (T t) := by
    apply hTm.continuousAt.eventually (eventually_gt_nhds ?_)
    simpa only [T, zero_smul, add_zero] using
      (show (1/4 : ℝ) < fiberMass g r w X by linarith)
  have hconst : (fun t => ∫ y, F t y ∂pointLaw g) =ᶠ[𝓝 (0 : ℝ)]
      (fun _ => (1 : ℂ)) := by
    filter_upwards [hnear] with t ht
    have hn := SFLean.Full.W.THW036.normalizedOrbital_sq_integral g r w (T t)
    have hpos : 0 ≤ fiberMass g r w (T t) := by linarith
    have hs : (1/2 : ℝ) ≤ Real.sqrt (fiberMass g r w (T t)) := by
      nlinarith [Real.sq_sqrt hpos, Real.sqrt_nonneg (fiberMass g r w (T t))]
    rw [max_eq_left hs, Real.sq_sqrt hpos, div_self (by linarith :
      fiberMass g r w (T t) ≠ 0)] at hn
    rw [hFeq, integral_complex_ofReal, hn, Complex.ofReal_one]
  have hz := hder.unique ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq hconst)
  rw [integral_const_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end SFLean.Full.W.CRM20
