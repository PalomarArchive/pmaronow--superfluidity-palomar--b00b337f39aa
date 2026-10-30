module

public import SFLean.Full.Fix2.THM1.Close

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2TA002
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Fix2.THM1

theorem tilt_absorption (alpha a C Cgrad B b D n m w E lam T z : ℝ)
    (hα : 0 < alpha) (ha : 0 < a) (hb : 0 < b) (hD : 0 ≤ D) (hn : 0 ≤ n)
    (hm : 0 ≤ m) (hw : 0 ≤ w) (hT : 0 ≤ T) (hz : 0 ≤ z)
    (hlam : 2*T*lam ≤ 1) (hB : 2*C/a ≤ B)
    (habs : 2*(Cgrad+1) ≤ a*alpha*b⁻¹^3)
    (hpen : alpha*(w+a*b⁻¹^3*m-C*D*n) ≤ E)
    (henergy : E ≤ Cgrad*m+T*(2*lam*m-z)) : m ≤ B*b^3*D*n := by
  have he : E ≤ (Cgrad+1)*m := by
    have hh := mul_le_mul_of_nonneg_right hlam hm
    nlinarith [mul_nonneg hT hz]
  have hhalf := mul_le_mul_of_nonneg_right habs hm
  have hbound : a*alpha*b⁻¹^3*m ≤ 2*C*alpha*D*n := by
    nlinarith [mul_nonneg hα.le hw]
  have hc : 0 < a*alpha*b⁻¹^3 := by positivity
  have hid : a*alpha*b⁻¹^3*((2*C/a)*b^3*D*n) = 2*C*alpha*D*n := by
    field_simp
  have hm' : m ≤ (2*C/a)*b^3*D*n := by
    apply (mul_le_mul_iff_right₀ hc).mp
    nlinarith [hid]
  have hmul := mul_le_mul_of_nonneg_right hB
    (mul_nonneg (mul_nonneg (pow_nonneg hb.le 3) hD) hn)
  exact hm'.trans (by nlinarith only [hmul])

theorem close_tilt_integrals (p : Parameters) (d : ThermalData p.geometry) (b Cgrad : ℝ)
    (hprob : IsProbabilityMeasure (equilibriumLaw p d))
    (hgrad : CloseGradientStatement p b Cgrad) (A : Finset Site)
    (hA : sitesValid p.geometry A) (lam : ℝ) :
    Integrable (fun X => Real.exp (2*lam*closeEnlargement p.geometry A (scale p b) X))
      (equilibriumLaw p d) ∧
    0 < (∫ X, Real.exp (2*lam*closeEnlargement p.geometry A (scale p b) X)
      ∂equilibriumLaw p d) ∧
    Integrable (fun X => closeEnlargement p.geometry A (scale p b) X *
      Real.exp (2*lam*closeEnlargement p.geometry A (scale p b) X)) (equilibriumLaw p d) := by
  let _ := hprob
  let Q := closeEnlargement (j:=p.N) p.geometry A (scale p b)
  have hQ := (hgrad A hA).1
  obtain ⟨L, hL⟩ := hQ.2.2.1
  obtain ⟨M, hM⟩ := hQ.2.2.2
  have hmeas : Measurable Q := hL.continuous.measurable
  have hb (X : Config p.N) : Real.exp (2*lam*Q X) ≤ Real.exp (2 * |lam| * M) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (hM X) (abs_nonneg lam)
    have hh' : lam * Q X ≤ |lam| * |Q X| := by
      simpa [abs_mul] using le_abs_self (lam*Q X)
    nlinarith
  have hi : Integrable (fun X => Real.exp (2*lam*Q X)) (equilibriumLaw p d) := by
    apply (integrable_const (Real.exp (2 * |lam| * M))).mono'
      ((hmeas.const_mul (2*lam)).exp.aestronglyMeasurable)
    filter_upwards [] with X
    simpa using hb X
  refine ⟨hi, integral_exp_pos hi, ?_⟩
  apply (integrable_const (M * Real.exp (2 * |lam| * M))).mono'
    ((hmeas.mul (hmeas.const_mul (2*lam)).exp).aestronglyMeasurable)
  filter_upwards [] with X
  change ‖Q X * Real.exp (2*lam*Q X)‖ ≤ M * Real.exp (2 * |lam| * M)
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using
    mul_le_mul (hM X) (hb X) (Real.exp_pos _).le ((abs_nonneg _).trans (hM X))

theorem close_tilt_signs (p : Parameters) (d : ThermalData p.geometry) (b Cgrad C0 : ℝ)
    (hprob : IsProbabilityMeasure (equilibriumLaw p d))
    (hgrad : CloseGradientStatement p b Cgrad) (hgeom : CloseComparisonStatement p b C0)
    (A : Finset Site) (hA : sitesValid p.geometry A) (lam : ℝ) (hlam : 0 ≤ lam) :
    0 ≤ Real.log (∫ X, Real.exp (2*lam*closeEnlargement p.geometry A (scale p b) X)
      ∂equilibriumLaw p d) ∧
    0 ≤ tiltedMean p d (closeEnlargement p.geometry A (scale p b)) lam := by
  let _ := hprob
  have hh := close_tilt_integrals p d b Cgrad hprob hgrad A hA lam
  have hQ : ∀ X : Config p.N, 0 ≤ closeEnlargement p.geometry A (scale p b) X :=
    fun X => (hgeom A hA X).1
  constructor
  · apply Real.log_nonneg
    calc
      (1 : ℝ) = ∫ _ : Config p.N, (1 : ℝ) ∂equilibriumLaw p d := by simp
      _ ≤ _ := integral_mono (integrable_const 1) hh.1 (fun X =>
        Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (by norm_num) hlam) (hQ X)))
  · apply div_nonneg _ hh.2.1.le
    exact integral_nonneg (fun X => mul_nonneg (hQ X) (Real.exp_pos _).le)

theorem spatial_regime_tilt_coefficient (p : Parameters) (b lam : ℝ) (hr : spatialRegime p b)
    (hlam : lam ∈ Icc 0 (scale p b)) : 2*p.T*lam ≤ 1 := by
  have hs : scale p b < 1/2 := hr.2.2.2.2.2.2.2
  have hT : 0 ≤ p.T := hr.1.2.2.2.1.le
  have hs0 : 0 ≤ scale p b := hlam.1.trans hlam.2
  have h₁ := mul_le_mul_of_nonneg_left hlam.2 hT
  have h₂ := mul_le_mul_of_nonneg_right hr.2.2.2.1 hs0
  nlinarith

end SFLean.Full.W.F2TA002
