module

public import SFLean.W.ACAL56.TiltTools

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL56
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem CloseTiltStatement_holds : SFLean.Full.Contrib.ACAL.CloseTiltStatement := by
  intro hposition hhalf p d b a C Cgrad C0 B hr hd hprob ha hC hC0 hCgrad hB
    hBbound habs hpen htilt hgeom hgrad A hA hsites lam hlam
  let _ := hprob
  have hb : 0 < b := hr.2.2.2.2.1
  let Q := closeEnlargement (j := p.N) p.geometry A (scale p b)
  have hQ := (hgrad A hsites).1
  have hQnonneg : ∀ X, 0 ≤ Q X := fun X => (hgeom A hsites X).1
  have hint := SFLean.Full.W.F2TA002.close_tilt_integrals
    p d b Cgrad hprob hgrad A hsites lam
  refine ⟨hint.1, hint.2.1, hint.2.2, ?_⟩
  let G := fun X => lam * Q X
  have hG : multiplierValid p.geometry p.N G := multiplier_const_mul hQ lam
  obtain ⟨hiG, hposG, sigma, hsigma, hk, hS, hrel, hintG, hintgrad, hupper⟩ := htilt G hG
  have hlaw := hposition p d hr.1 hd (hhalf p d hr.1 hd) G hG hiG hposG
    sigma hsigma hrel
  obtain ⟨L, hL⟩ := hQ.2.2.1
  have hiQexp : Integrable (fun X => Q X * Real.exp (2*G X)) (equilibriumLaw p d) := by
    simpa only [G, mul_assoc] using hint.2.2
  have hmeanlaw := tilted_observable_integral (equilibriumLaw p d) G Q
    (hL.continuous.measurable.const_mul lam) hiG hposG hiQexp
  have hiQ : Integrable Q (positionLaw sigma) := by
    rw [hlaw]
    exact hmeanlaw.1
  have hmean : expect sigma Q = tiltedMean p d Q lam := by
    unfold expect
    rw [hlaw]
    simpa only [tiltedMean, tiltMoment, G, mul_assoc] using hmeanlaw.2
  have hGmean : expect sigma G = lam * expect sigma Q := integral_const_mul lam Q
  have hlog : 0 ≤ Real.log (tiltMoment p d G) := by
    simpa only [tiltMoment, G, mul_assoc] using
      (SFLean.Full.W.F2TA002.close_tilt_signs p d b Cgrad C0
        hprob hgrad hgeom A hsites lam hlam.1).1
  have hs : 0 < scale p b := SFLean.Full.Fix2.THM1.scale_pos_v2 p b hr.1 hr.2.2.2.2.1
  have hgradexpect : expect sigma (gradientSq G) ≤ Cgrad * expect sigma Q :=
    expect_gradient_const_mul_le sigma Q (scale p b) lam Cgrad hs
      hlam.1 hlam.2 hCgrad.le hQnonneg hiQ hintgrad (hgrad A hsites).2
  have henergy : functional p (fun _ => 0) sigma - freeEnergy p p.N (fun _ => 0) ≤
      Cgrad * expect sigma Q + p.T * (2*lam*expect sigma Q - Real.log (tiltMoment p d G)) := by
    rw [hGmean] at hupper
    nlinarith only [hupper, hgradexpect]
  have hzero : smallField (fun _ : Point => 0) := by
    exact ⟨measurable_const, by intro x; norm_num⟩
  have hpenalty := hpen A hA hsites p.N le_rfl (fun _ => 0) hzero sigma hsigma hk
  have hcompare : expect sigma Q ≤
      expect sigma (localizedClose p.geometry A (scale p b)) :=
    integral_mono hiQ hpenalty.2.2.2.1 (fun X => (hgeom A hsites X).2.1)
  have hpenbound : p.alpha * (expect sigma (weightedCount p.geometry A) +
      a*b⁻¹^3*expect sigma Q - C*density p*(A.card : ℝ)) ≤
      functional p (fun _ => 0) sigma - freeEnergy p p.N (fun _ => 0) := by
    have hc := mul_le_mul_of_nonneg_left hcompare
      (show 0 ≤ a*b⁻¹^3 by positivity)
    calc
      _ ≤ p.alpha * (expect sigma (weightedCount p.geometry A) +
          a*b⁻¹^3*expect sigma (localizedClose p.geometry A (scale p b)) -
          C*density p*(A.card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hr.1.2.2.1.le
        linarith only [hc]
      _ ≤ _ := hpenalty.2.2.2.2
  have hw : 0 ≤ expect sigma (weightedCount p.geometry A) := by
    apply integral_nonneg
    intro X
    unfold weightedCount
    split_ifs <;> positivity
  have hm : 0 ≤ expect sigma Q := integral_nonneg hQnonneg
  have hbound := SFLean.Full.W.F2TA002.tilt_absorption
    p.alpha a C Cgrad B b (density p) (A.card : ℝ)
    (expect sigma Q)
    (expect sigma (weightedCount p.geometry A))
    (functional p (fun _ => 0) sigma - freeEnergy p p.N (fun _ => 0))
    lam p.T (Real.log (tiltMoment p d G)) hr.1.2.2.1 ha hr.2.2.2.2.1
    hr.1.2.2.2.2.le (Nat.cast_nonneg _) hm hw hr.1.2.2.2.1.le hlog
    (SFLean.Full.W.F2TA002.spatial_regime_tilt_coefficient p b lam hr hlam)
    hBbound habs hpenbound henergy
  rwa [hmean] at hbound

end SFLean.Full.W.ACAL56
