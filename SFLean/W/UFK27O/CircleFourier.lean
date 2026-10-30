module

public import SFLean.W.UFK27O.Characters
public import SFLean.W.UFK10S.KernelEstimate

@[expose] public section

/-! Fourier coefficients of the one-dimensional periodized Gaussian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK27O

open Operators Contrib.BHYP UFK10S

theorem lineGaussian_exp_integral (a : ℝ) (ha : 0 < a) (X θ : ℝ) :
    (∫ r, (lineGaussian a (r - X) : ℂ) * Complex.exp (θ * r * Complex.I)) =
      Complex.exp (θ * X * Complex.I) * (Real.exp (-a * θ ^ 2) : ℂ) := by
  let v : NNReal := ⟨2 * a, by positivity⟩
  have hv : v ≠ 0 := by
    intro h
    have h2 := congrArg NNReal.toReal h
    rw [show (v : ℝ) = 2 * a from rfl, NNReal.coe_zero] at h2
    linarith
  have hc := ProbabilityTheory.charFun_gaussianReal (μ := X) (v := v) θ
  rw [charFun_apply_real, ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv] at hc
  have hg (r : ℝ) : lineGaussian a (r - X) = ProbabilityTheory.gaussianPDFReal X v r := by
    rw [lineGaussian_pdf a _ ha, ProbabilityTheory.gaussianPDFReal_sub, zero_add]
  simp_rw [hg]
  simp only [Complex.real_smul] at hc
  rw [hc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hv2 : ((v : ℝ) : ℂ) = 2 * (a : ℂ) := by
    rw [show (v : ℝ) = 2 * a from rfl]
    push_cast
    ring
  rw [hv2]
  push_cast
  ring

theorem lineGaussian_exp_integrable (a : ℝ) (ha : 0 < a) (X θ : ℝ) :
    Integrable (fun r : ℝ => (lineGaussian a (r - X) : ℂ) * Complex.exp (θ * r * Complex.I)) := by
  have hi : Integrable (fun r : ℝ => lineGaussian a (r - X)) := by
    have hg (r : ℝ) : lineGaussian a (r - X) =
        ProbabilityTheory.gaussianPDFReal X ⟨2 * a, by positivity⟩ r := by
      rw [lineGaussian_pdf a _ ha, ProbabilityTheory.gaussianPDFReal_sub, zero_add]
    simp_rw [hg]
    exact ProbabilityTheory.integrable_gaussianPDFReal _ _
  refine (hi.ofReal (𝕜 := ℂ)).mul_bdd (c := 1) ?_ ?_
  · exact (by fun_prop : Continuous (fun r : ℝ => Complex.exp (θ * r * Complex.I))).aestronglyMeasurable
  · exact Eventually.of_forall fun r => by
      rw [Complex.norm_exp]
      simp

theorem periodize_integral (L : Length) (φ : ℝ → ℂ) (hφ : Integrable φ) :
    (∑' k : ℤ, ∫ u in Ico 0 L.val, φ (u + L.val * (k : ℝ)) ∂realLebesgue) =
      ∫ u, φ u ∂realLebesgue := by
  have hr : realLebesgue = (MeasureTheory.volume : Measure ℝ) := rfl
  rw [hr]
  let e : ℤ ≃ AddSubgroup.zmultiples L.val :=
    Equiv.ofInjective (fun n : ℤ => n • L.val) (zsmul_left_strictMono L.property).injective
  have h := (isAddFundamentalDomain_Ioc L.property 0).integral_eq_tsum'' φ hφ
  simp only [zero_add] at h
  rw [h, ← e.tsum_eq]
  apply tsum_congr
  intro k
  rw [restrict_Ico_eq_restrict_Ioc]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  change φ (u + L.val * (k : ℝ)) = φ ((e k : ℝ) + u)
  congr 1
  change u + L.val * (k : ℝ) = k • L.val + u
  rw [zsmul_eq_mul]
  ring

theorem circleRepresentative_coe (L : Length) {u : ℝ} (hu : u ∈ Ico 0 L.val) :
    circleRepresentative L (u : AddCircle L.val) = u := by
  have hu' : u ∈ Ico 0 (0 + L.val) := by simpa using hu
  simp only [circleRepresentative, AddCircle.equivIco_coe_eq hu']

theorem circleGaussian_toReal_eq (L : Length) (a : ℝ) (ha : 0 < a) (x y : AddCircle L.val) :
    (circleGaussian L a x y).toReal = ∑' k : ℤ,
      lineGaussian a (circleRepresentative L y - circleRepresentative L x + L.val * (k : ℝ)) := by
  have hs : Summable (fun k : ℤ =>
      lineGaussian a (circleRepresentative L y - circleRepresentative L x + L.val*(k : ℝ))) :=
    (HFKA.shiftedGaussian_summable (4*a) L.val
      (circleRepresentative L y - circleRepresentative L x) (by positivity) L.property).mul_left _
  unfold circleGaussian
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => lineGaussian_nonneg a _ ha.le) hs,
    ENNReal.toReal_ofReal (tsum_nonneg fun k => lineGaussian_nonneg a _ ha.le)]

theorem circleGaussian_fourier (L : Length) (a : ℝ) (ha : 0 < a) (x : AddCircle L.val)
    (m : ℤ) :
    (∫ y, ((circleGaussian L a x y).toReal : ℂ) * fourier m y ∂circleLaw L) =
      (Real.exp (-a * (2 * Real.pi * m / L.val) ^ 2) : ℂ) * fourier m x := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  set X := circleRepresentative L x with hX
  set θ : ℝ := 2 * Real.pi * m / L.val with hθ
  let φ : ℝ → ℂ := fun r =>
    (lineGaussian a (r - X) : ℂ) * Complex.exp (θ * r * Complex.I)
  have hfourier (r : ℝ) : fourier m (r : AddCircle L.val) = Complex.exp (θ * r * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    rw [hθ]
    push_cast
    field_simp
  have hper (r : ℝ) (k : ℤ) :
      Complex.exp (θ * ((r + L.val * k : ℝ) : ℂ) * Complex.I) =
        Complex.exp (θ * r * Complex.I) := by
    rw [← hfourier, ← hfourier]
    congr 1
    rw [show r + L.val * k = r + (k : ℤ) • L.val by rw [zsmul_eq_mul]; ring,
      QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero,
      add_zero]
  have hmeasF : Measurable (fun y : AddCircle L.val =>
      ((circleGaussian L a x y).toReal : ℂ) * fourier m y) :=
    (Complex.measurable_ofReal.comp
      ((measurable_circleGaussian L a).of_uncurry_left.ennreal_toReal)).mul
      (fourier m).continuous.measurable
  unfold circleLaw
  rw [integral_map AddCircle.measurable_mk'.aemeasurable hmeasF.aestronglyMeasurable]
  have hpt : ∀ u ∈ Ico 0 L.val,
      ((circleGaussian L a x (u : AddCircle L.val)).toReal : ℂ) *
        fourier m (u : AddCircle L.val) = ∑' k : ℤ, φ (u + L.val * (k : ℝ)) := by
    intro u hu
    rw [circleGaussian_toReal_eq L a ha, circleRepresentative_coe L hu, Complex.ofReal_tsum,
      ← tsum_mul_right, hfourier]
    apply tsum_congr
    intro k
    simp only [φ]
    rw [hper u k]
    congr 2
    rw [hX]
    ring
  rw [setIntegral_congr_fun measurableSet_Ico hpt]
  have hint : Integrable φ := lineGaussian_exp_integrable a ha X θ
  have hnorm (r : ℝ) : ‖φ r‖ₑ = ENNReal.ofReal (lineGaussian a (r - X)) := by
    rw [← ofReal_norm_eq_enorm]
    congr 1
    simp only [φ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [show (θ : ℂ) * (r : ℂ) * Complex.I = ((θ * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_nonneg (lineGaussian_nonneg a _ ha.le)]
  have hmeasG : Measurable (fun r : ℝ => ENNReal.ofReal (lineGaussian a (r - X))) := by
    unfold lineGaussian
    fun_prop
  have hmeasφ : Measurable φ := by
    simp only [φ]
    unfold lineGaussian
    fun_prop
  have hfin : (∑' k : ℤ, ∫⁻ u in Ico 0 L.val, ‖φ (u + L.val * (k : ℝ))‖ₑ ∂realLebesgue) ≠ ⊤ := by
    simp_rw [hnorm]
    rw [← lintegral_tsum (f := fun (k : ℤ) (u : ℝ) =>
      ENNReal.ofReal (lineGaussian a (u + L.val * (k : ℝ) - X)))
      (fun k => (hmeasG.comp (measurable_id.add_const _)).aemeasurable)]
    rw [periodize_lintegral L (fun r => ENNReal.ofReal (lineGaussian a (r - X))) hmeasG]
    have hg (r : ℝ) : lineGaussian a (r - X) =
        ProbabilityTheory.gaussianPDFReal X ⟨2 * a, by positivity⟩ r := by
      rw [lineGaussian_pdf a _ ha, ProbabilityTheory.gaussianPDFReal_sub, zero_add]
    simp_rw [hg]
    rw [show realLebesgue = (MeasureTheory.volume : Measure ℝ) from rfl,
      ProbabilityTheory.lintegral_gaussianPDFReal_eq_one]
    · exact ENNReal.one_ne_top
    · apply ne_of_gt
      change 0 < 2 * a
      positivity
  rw [integral_tsum (f := fun (k : ℤ) (u : ℝ) => φ (u + L.val * (k : ℝ)))
    (fun k => (hmeasφ.comp (measurable_id.add_const _)).aestronglyMeasurable)
    hfin, periodize_integral L φ hint,
    show realLebesgue = (MeasureTheory.volume : Measure ℝ) from rfl,
    lineGaussian_exp_integral a ha X θ]
  have hx : fourier m x = Complex.exp (θ * X * Complex.I) := by
    rw [← hfourier, hX]
    congr 1
    exact (AddCircle.coe_equivIco (p := L.val) (a := 0)).symm
  rw [hx, mul_comm]

end SFLean.Full.W.UFK27O
