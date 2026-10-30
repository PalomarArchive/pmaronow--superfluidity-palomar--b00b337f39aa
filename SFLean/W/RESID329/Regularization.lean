module

public import SFLean.W.RESID329.Shrink

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Classical MeasureTheory Set Filter
open scoped Topology ContDiff NNReal Convolution

namespace SFLean.Full.W.RESID329

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.ACAL40

def pointRadius (K : NNReal) (n : ℕ) : ℝ := mollifierRadius n / (K + 1)

theorem pointRadius_pos (K : NNReal) (n : ℕ) : 0 < pointRadius K n :=
  div_pos (mollifierRadius_pos n) (by positivity)

theorem pointRadius_tendsto (K : NNReal) : Tendsto (pointRadius K) atTop (𝓝 0) := by
  change Tendsto (fun n => mollifierRadius n / ((K : ℝ) + 1)) atTop (𝓝 0)
  simpa only [zero_div] using mollifierRadius_tendsto.div_const ((K : ℝ) + 1)

def pointBump (K : NNReal) (n : ℕ) : ContDiffBump (0 : Point) where
  rIn := pointRadius K n / 2
  rOut := pointRadius K n
  rIn_pos := half_pos (pointRadius_pos K n)
  rIn_lt_rOut := half_lt_self (pointRadius_pos K n)

def pointMollified (K : NNReal) (f : Point → ℝ) (n : ℕ) : Point → ℝ :=
  mollified euclideanLaw (pointBump K n) f

def supportedApproximation (K : NNReal) (f : Point → ℝ) (n : ℕ) : Point → ℝ :=
  shrink (mollifierRadius n) ∘ pointMollified K f n

theorem pointMollified_smooth {K : NNReal} {f : Point → ℝ}
    (hf : LipschitzWith K f) (n : ℕ) : ContDiff ℝ ∞ (pointMollified K f n) := by
  let : euclideanLaw.IsAddHaarMeasure := by
    unfold euclideanLaw realLaw
    infer_instance
  exact mollified_smooth _ _ hf.continuous

theorem pointMollified_lipschitz {K : NNReal} {f : Point → ℝ}
    (hf : LipschitzWith K f) (n : ℕ) : LipschitzWith K (pointMollified K f n) := by
  let : euclideanLaw.IsAddHaarMeasure := by
    unfold euclideanLaw realLaw
    infer_instance
  exact mollified_lipschitz _ _ hf

theorem pointMollified_bound {K : NNReal} {f : Point → ℝ}
    (hf : LipschitzWith K f) (hb : ∀ x, |f x| ≤ 1) (n : ℕ) (x : Point) :
    |pointMollified K f n x| ≤ 1 := by
  let : euclideanLaw.IsAddHaarMeasure := by
    unfold euclideanLaw realLaw
    infer_instance
  exact mollified_bound _ _ hf.continuous hb x

theorem pointMollified_error {K : NNReal} {f : Point → ℝ}
    (hf : LipschitzWith K f) (n : ℕ) (x : Point) :
    |pointMollified K f n x - f x| ≤ (K : ℝ) * pointRadius K n := by
  let : euclideanLaw.IsAddHaarMeasure := by
    unfold euclideanLaw realLaw
    infer_instance
  apply (pointBump K n).dist_normed_convolution_le hf.continuous.aestronglyMeasurable
  intro y hy
  exact (hf.dist_le_mul y x).trans
    (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le K.coe_nonneg)

theorem pointRadius_bound (K : NNReal) (n : ℕ) :
    (K : ℝ) * pointRadius K n ≤ mollifierRadius n := by
  unfold pointRadius
  have hK : (0 : ℝ) < K + 1 := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hK]
  nlinarith [mollifierRadius_pos n]

theorem pointMollified_tendsto {K : NNReal} {f : Point → ℝ}
    (hf : LipschitzWith K f) (x : Point) :
    Tendsto (fun n => pointMollified K f n x) atTop (𝓝 (f x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (pointMollified_error hf · x)
  simpa only [mul_zero] using (pointRadius_tendsto K).const_mul (K : ℝ)

theorem pointMollified_periodic {g : Geometry} {K : NNReal} {f : Point → ℝ}
    (hp : periodicReal g 1 (fun X => f (X 0))) (n : ℕ) :
    periodicReal g 1 (fun X => pointMollified K f n (X 0)) := by
  cases g with
  | container U => trivial
  | torus L =>
    intro z X
    apply congrArg Complex.ofReal
    change (∫ y, (pointBump K n).normed euclideanLaw y *
      f ((fun c => X 0 c + L.val * (z 0 c : ℝ)) - y) ∂euclideanLaw) = _
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    have he : (fun c => X 0 c + L.val * (z 0 c : ℝ)) - y =
        fun c => (X 0 - y) c + L.val * (z 0 c : ℝ) := by
      ext c
      simp only [Pi.sub_apply]
      ring
    dsimp only
    have hp' := Complex.ofReal_injective (hp z (fun _ => X 0 - y))
    change f (fun c => (X 0 - y) c + L.val * (z 0 c : ℝ)) = f (X 0 - y) at hp'
    rw [he, hp']
    rfl

theorem supportedApproximation_smooth {K : NNReal} {f : Point → ℝ}
    (hf : LipschitzWith K f) (n : ℕ) : ContDiff ℝ ∞ (supportedApproximation K f n) :=
  (shrink_smooth _).comp (pointMollified_smooth hf n)

theorem supportedApproximation_lipschitz {K R : NNReal} {f : Point → ℝ}
    (hf : LipschitzWith K f) (hR : LipschitzWith R removedProfile) (n : ℕ) :
    LipschitzWith ((1 + R) * K) (supportedApproximation K f n) :=
  (shrink_lipschitz hR (mollifierRadius_pos n)).comp (pointMollified_lipschitz hf n)

theorem supportedApproximation_bound {K : NNReal} {f : Point → ℝ}
    (hf : LipschitzWith K f) (hb : ∀ x, |f x| ≤ 1) (n : ℕ) (x : Point) :
    |supportedApproximation K f n x| ≤ 1 :=
  (shrink_bound (mollifierRadius_pos n).ne' _).trans (pointMollified_bound hf hb n x)

theorem supportedApproximation_support {K : NNReal} {f : Point → ℝ}
    (hf : LipschitzWith K f) (n : ℕ) :
    tsupport (supportedApproximation K f n) ⊆ tsupport f := by
  apply closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  by_contra hxf
  have hf0 := image_eq_zero_of_notMem_tsupport hxf
  have he := (pointMollified_error hf n x).trans (pointRadius_bound K n)
  rw [hf0, sub_zero] at he
  exact hx (shrink_zero (mollifierRadius_pos n) he)

theorem supportedApproximation_periodic {g : Geometry} {K : NNReal} {f : Point → ℝ}
    (hp : periodicReal g 1 (fun X => f (X 0))) (n : ℕ) :
    periodicReal g 1 (fun X => supportedApproximation K f n (X 0)) := by
  cases g with
  | container U => trivial
  | torus L =>
    intro z X
    apply congrArg Complex.ofReal
    exact congrArg (shrink (mollifierRadius n))
      (Complex.ofReal_injective (pointMollified_periodic hp n z X))

theorem supportedApproximation_tendsto {K : NNReal} {f : Point → ℝ}
    (hf : LipschitzWith K f) (x : Point) :
    Tendsto (fun n => supportedApproximation K f n x) atTop (𝓝 (f x)) := by
  have he : Tendsto (fun n => supportedApproximation K f n x - pointMollified K f n x)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => shrink_error (mollifierRadius_pos n) _)
    simpa only [mul_zero] using mollifierRadius_tendsto.const_mul 2
  simpa only [sub_add_cancel, zero_add] using he.add (pointMollified_tendsto hf x)

end SFLean.Full.W.RESID329
