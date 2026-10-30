module

public import SFLean.Full.Operators.PathInterfaces
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.OPW054

open SFLean.Full.Operators

def rotationSlope (a b ω : ℝ) : ℂ :=
  -Complex.I * (a : ℂ) + ((ω * b / 2 : ℝ) : ℂ)

theorem rotationPhase_contDiff (a b : ℝ) :
    ContDiff ℝ 2 (rotationPhase a b) := by
  unfold rotationPhase
  have h₁ : ContDiff ℝ 2 (fun s : ℝ => ((s * a : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)
  have h₂ : ContDiff ℝ 2 (fun s : ℝ => ((s ^ 2 / 4 * b : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (((contDiff_id.pow 2).div_const 4).mul contDiff_const)
  exact Complex.contDiff_exp.comp ((contDiff_const.mul h₁).add h₂)

theorem rotationSlope_hasDerivAt (a b ω : ℝ) :
    HasDerivAt (rotationSlope a b) ((b / 2 : ℝ) : ℂ) ω := by
  have h := (((hasDerivAt_id ω).mul_const b).div_const 2).ofReal_comp
  change HasDerivAt
    (fun s : ℝ => -Complex.I * (a : ℂ) + ((s * b / 2 : ℝ) : ℂ)) _ ω
  simpa [rotationSlope] using h.const_add (-Complex.I * (a : ℂ))

theorem rotationPhase_hasDerivAt (a b ω : ℝ) :
    HasDerivAt (rotationPhase a b)
      (rotationSlope a b ω * rotationPhase a b ω) ω := by
  have h := ((((hasDerivAt_id ω).mul_const a).ofReal_comp).const_mul (-Complex.I)).add
    (((((hasDerivAt_id ω).pow 2).div_const 4).mul_const b).ofReal_comp)
  have he : HasDerivAt
      (fun s : ℝ => -Complex.I * ((s * a : ℝ) : ℂ) + ((s ^ 2 / 4 * b : ℝ) : ℂ))
      (rotationSlope a b ω) ω := by
    convert h using 1
    · rfl
    · simp [rotationSlope]
      ring
  change HasDerivAt (fun s => Complex.exp
    (-Complex.I * ((s * a : ℝ) : ℂ) + ((s ^ 2 / 4 * b : ℝ) : ℂ))) _ ω
  convert he.cexp using 1
  exact mul_comm _ _

theorem rotationPhase_deriv (a b : ℝ) :
    deriv (rotationPhase a b) = fun ω => rotationSlope a b ω * rotationPhase a b ω := by
  funext ω
  exact (rotationPhase_hasDerivAt a b ω).deriv

theorem rotationPhase_iteratedDeriv_two (a b ω : ℝ) :
    iteratedDeriv 2 (rotationPhase a b) ω =
      (((b / 2 : ℝ) : ℂ) + rotationSlope a b ω ^ 2) * rotationPhase a b ω := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    rotationPhase_deriv]
  have h := (rotationSlope_hasDerivAt a b ω).mul (rotationPhase_hasDerivAt a b ω)
  exact h.deriv.trans (by ring)

theorem rotationPhase_norm (a b ω : ℝ) :
    ‖rotationPhase a b ω‖ = Real.exp (ω ^ 2 / 4 * b) := by
  rw [rotationPhase, Complex.norm_exp]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem rotationSlope_norm_le (a b ω r C : ℝ) (hb : 0 ≤ b) (hbC : b ≤ C)
    (hr : 0 ≤ r) (hω : ω ∈ Icc (-r) r) :
    ‖rotationSlope a b ω‖ ≤ |a| + r * C / 2 := by
  have hωr : |ω| ≤ r := abs_le.mpr hω
  calc
    ‖rotationSlope a b ω‖ ≤ ‖-Complex.I * (a : ℂ)‖ + ‖((ω * b / 2 : ℝ) : ℂ)‖ :=
      norm_add_le _ _
    _ = |a| + |ω| * b / 2 := by
      simp [abs_of_nonneg hb]
    _ ≤ |a| + r * C / 2 := by
      have h := mul_le_mul hωr hbC hb hr
      linarith

theorem rotationPhase_norm_le (a b ω r C : ℝ) (hb : 0 ≤ b) (hbC : b ≤ C)
    (_hr : 0 ≤ r) (hω : ω ∈ Icc (-r) r) :
    ‖rotationPhase a b ω‖ ≤ Real.exp (r ^ 2 / 4 * C) := by
  rw [rotationPhase_norm, Real.exp_le_exp]
  have hs : ω ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hω.2) (show 0 ≤ r + ω by linarith [hω.1])]
  have h := mul_le_mul (div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 4))
    hbC hb (by positivity : 0 ≤ r ^ 2 / 4)
  exact h

section Measurability

variable {P : Type*} [MeasurableSpace P] {μ : Measure P} {a b : P → ℝ}

theorem rotationSlope_aestronglyMeasurable (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (ω : ℝ) :
    AEStronglyMeasurable (fun p => rotationSlope (a p) (b p) ω) μ := by
  change AEStronglyMeasurable
    (fun p => -Complex.I * (a p : ℂ) + ((ω * b p / 2 : ℝ) : ℂ)) μ
  simp only [div_eq_mul_inv]
  exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable ha).const_mul
    (-Complex.I)).add
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((hb.const_mul ω).mul_const (2 : ℝ)⁻¹))

theorem rotationPhase_aestronglyMeasurable (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (ω : ℝ) :
    AEStronglyMeasurable (fun p => rotationPhase (a p) (b p) ω) μ := by
  exact Complex.continuous_exp.comp_aestronglyMeasurable
    (((Complex.continuous_ofReal.comp_aestronglyMeasurable (ha.const_mul ω)).const_mul
      (-Complex.I)).add
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hb.const_mul (ω ^ 2 / 4))))

theorem rotationPhase_iteratedDeriv_aestronglyMeasurable
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (j : ℕ) (hj : j ≤ 2) (ω : ℝ) :
    AEStronglyMeasurable (fun p => iteratedDeriv j (rotationPhase (a p) (b p)) ω) μ := by
  have hS := rotationSlope_aestronglyMeasurable ha hb ω
  have hF := rotationPhase_aestronglyMeasurable ha hb ω
  interval_cases j
  · simpa only [iteratedDeriv_zero] using hF
  · simp_rw [iteratedDeriv_one, rotationPhase_deriv]
    exact hS.mul hF
  · simp_rw [rotationPhase_iteratedDeriv_two]
    have hb₂ : AEStronglyMeasurable (fun p => ((b p / 2 : ℝ) : ℂ)) μ := by
      simpa only [div_eq_mul_inv] using
        Complex.continuous_ofReal.comp_aestronglyMeasurable (hb.mul_const (2 : ℝ)⁻¹)
    exact (hb₂.add (hS.pow 2)).mul hF

end Measurability

def rotationMajorant (r C a : ℝ) : ℝ :=
  Real.exp (r ^ 2 / 4 * C) *
    (1 + (|a| + r * C / 2) + (C / 2 + (|a| + r * C / 2) ^ 2))

theorem rotationPhase_iteratedDeriv_norm_le (a b ω r C : ℝ)
    (hb : 0 ≤ b) (hbC : b ≤ C) (hr : 0 ≤ r) (hω : ω ∈ Icc (-r) r)
    (j : ℕ) (hj : j ≤ 2) :
    ‖iteratedDeriv j (rotationPhase a b) ω‖ ≤ rotationMajorant r C a := by
  let B := |a| + r * C / 2
  let E := Real.exp (r ^ 2 / 4 * C)
  have hC : 0 ≤ C := hb.trans hbC
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hS : ‖rotationSlope a b ω‖ ≤ B :=
    rotationSlope_norm_le a b ω r C hb hbC hr hω
  have hF : ‖rotationPhase a b ω‖ ≤ E :=
    rotationPhase_norm_le a b ω r C hb hbC hr hω
  have h0 : 1 ≤ 1 + B + (C / 2 + B ^ 2) := by nlinarith [sq_nonneg B]
  have h1 : B ≤ 1 + B + (C / 2 + B ^ 2) := by nlinarith [sq_nonneg B]
  have h2 : C / 2 + B ^ 2 ≤ 1 + B + (C / 2 + B ^ 2) := by linarith
  change ‖iteratedDeriv j (rotationPhase a b) ω‖ ≤ E * (1 + B + (C / 2 + B ^ 2))
  interval_cases j
  · rw [iteratedDeriv_zero]
    exact hF.trans (le_mul_of_one_le_right hE h0)
  · rw [iteratedDeriv_one, rotationPhase_deriv, norm_mul]
    calc
      _ ≤ B * E := mul_le_mul hS hF (norm_nonneg _) hB
      _ ≤ E * (1 + B + (C / 2 + B ^ 2)) := by
        simpa only [mul_comm B E] using mul_le_mul_of_nonneg_left h1 hE
  · rw [rotationPhase_iteratedDeriv_two, norm_mul]
    have hQ : ‖((b / 2 : ℝ) : ℂ) + rotationSlope a b ω ^ 2‖ ≤ C / 2 + B ^ 2 := by
      calc
        _ ≤ ‖((b / 2 : ℝ) : ℂ)‖ + ‖rotationSlope a b ω ^ 2‖ := norm_add_le _ _
        _ = b / 2 + ‖rotationSlope a b ω‖ ^ 2 := by simp [abs_of_nonneg hb]
        _ ≤ C / 2 + B ^ 2 := by gcongr
    calc
      _ ≤ (C / 2 + B ^ 2) * E :=
        mul_le_mul hQ hF (norm_nonneg _) (by positivity)
      _ ≤ E * (1 + B + (C / 2 + B ^ 2)) := by
        simpa only [mul_comm (C / 2 + B ^ 2) E] using mul_le_mul_of_nonneg_left h2 hE

theorem rotationMajorant_integrable {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsFiniteMeasure μ] {area : P → ℝ} (ha : MemLp area 2 μ)
    (r C : ℝ) : Integrable (fun p => rotationMajorant r C (area p)) μ := by
  have hB : Integrable (fun p => |area p| + r * C / 2) μ := by
    simpa only [Real.norm_eq_abs, Pi.add_def] using
      (ha.norm.integrable (by norm_num)).add (integrable_const (r * C / 2))
  have hB₂ : Integrable (fun p => (|area p| + r * C / 2) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, Pi.add_apply] using
      (ha.norm.add (memLp_const (r * C / 2))).integrable_sq
  exact (((integrable_const 1).add hB).add ((integrable_const (C / 2)).add hB₂)).const_mul
    (Real.exp (r ^ 2 / 4 * C))

theorem RotationDerivativeDominationStatement_holds {P : Type*} [MeasurableSpace P] :
    SFLean.Full.Operators.RotationDerivativeDominationStatement (P := P) := by
  intro μ area radiusTime hμ ha hb hbound
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hμ⟩
  rcases hbound with ⟨C, _hC, hbound⟩
  refine ⟨fun p => rotationPhase_contDiff (area p) (radiusTime p),
    fun ω => rotationPhase_aestronglyMeasurable ha.aestronglyMeasurable
      hb.aestronglyMeasurable ω, ?_⟩
  intro r hr
  refine ⟨fun p => rotationMajorant r C (area p), rotationMajorant_integrable ha r C, ?_⟩
  intro j hj ω hω
  refine ⟨rotationPhase_iteratedDeriv_aestronglyMeasurable ha.aestronglyMeasurable
    hb.aestronglyMeasurable j hj ω, ?_⟩
  filter_upwards [hbound] with p hp
  exact rotationPhase_iteratedDeriv_norm_le (area p) (radiusTime p) ω r C
    hp.1 hp.2 hr.le hω j hj

end SFLean.Full.W.OPW054
