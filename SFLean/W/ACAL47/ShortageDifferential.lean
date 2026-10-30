module

public import SFLean.W.ACAL47.TiltEstimate

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL47

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem ShortageDifferentialStatement_holds :
    SFLean.Full.Contrib.ACAL.ShortageDifferentialStatement := by
  intro hposition hhalf p d hcert A phi apenalty B a Cphi
    hp hprob _hA hprofile _ha _hapenalty hB hbudget hpenalty htilt
  let : IsProbabilityMeasure (equilibriumLaw p d) := hprob
  have hprofile' := SFLean.Full.Fix2.THM1.shortageProfile_forget_v2 p A phi Cphi hprofile
  obtain ⟨K, hK⟩ := hprofile'.1.2.2.1
  have hQ : Measurable (particleSum (j := p.N) phi) := hK.continuous.measurable
  have hbound := hprofile'.1.2.2.2
  have hint (lambda : ℝ) :
      Integrable (fun X => Real.exp (-2*lambda*particleSum phi X)) (equilibriumLaw p d) :=
    F2TA003.bounded_exp_integrable (equilibriumLaw p d) _ hQ hbound (-2*lambda)
  have hcalculus := bounded_negative_log_moment (equilibriumLaw p d) _ hQ hbound
  constructor
  · intro lambda _hlambda
    exact ⟨hint lambda, integral_exp_pos (hint lambda)⟩
  · refine ⟨hcalculus.1.continuousOn, ?_, ?_⟩
    · simp [negativeLogMoment]
    · intro lambda hlambda hguard
      let G : Config p.N → ℝ := fun X => -lambda*particleSum phi X
      have hG : multiplierValid p.geometry p.N G :=
        multiplierValid_const_mul hprofile'.1 (-lambda)
      obtain ⟨hi, hpos, sigma, hsigma, hkin, _hentropy, hrelation, _hGi, hgradi, henergy⟩ :=
        htilt G hG
      obtain ⟨_hS, hQi, hpen⟩ := hpenalty sigma hsigma hkin
      have hgrad := shortage_tilt_gradient p A phi Cphi lambda hprofile' hprofile.1.le
        ⟨hlambda.1.le, hlambda.2.le⟩ sigma hQi hgradi
      have hmoment : tiltMoment p d G =
          ∫ X, Real.exp (-2*lambda*particleSum phi X) ∂equilibriumLaw p d := by
        unfold tiltMoment
        apply integral_congr_ae
        filter_upwards [] with X
        congr 1
        dsimp [G]
        ring
      have hlog : -Real.log (tiltMoment p d G) = negativeLogMoment p d phi lambda := by
        rw [hmoment]
        rfl
      have henergy' : functional p (fun _ => 0) sigma - freeEnergy p p.N (fun _ => 0) ≤
          Cphi*expect sigma (particleSum phi)+p.T*negativeLogMoment p d phi lambda := by
        calc
          _ ≤ expect sigma (gradientSq G)+p.T*(2*expect sigma G-Real.log (tiltMoment p d G)) :=
            henergy
          _ ≤ Cphi*expect sigma (particleSum phi)+p.T*(-Real.log (tiltMoment p d G)) :=
            add_le_add hgrad.1 (mul_le_mul_of_nonneg_left
              (by linarith [hgrad.2]) hp.2.2.2.1.le)
          _ = _ := by rw [hlog]
      have hmeanLower : a*density p*(A.card : ℝ) ≤ expect sigma (particleSum phi) :=
        shortage_scalar_barrier p.alpha p.T (density p) (A.card : ℝ) apenalty B a Cphi
          (expect sigma (particleSum phi)) (negativeLogMoment p d phi lambda)
          hp.2.2.1 hp.2.2.2.1.le hp.2.2.2.2.le (Nat.cast_nonneg _) hB hprofile.1
          hbudget hguard (hpen.trans henergy')
      have hlaw := hposition p d hp hcert (hhalf p d hp hcert) G hG hi hpos sigma hsigma hrelation
      obtain ⟨M, hM⟩ := hbound
      have hiQexp : Integrable
          (fun X => particleSum phi X*Real.exp (-2*lambda*particleSum phi X))
          (equilibriumLaw p d) :=
        (hint lambda).bdd_mul hQ.aestronglyMeasurable
          (ae_of_all _ (fun X => by simpa only [Real.norm_eq_abs] using hM X))
      have hdensity :
          (fun X => ENNReal.ofReal (Real.exp (2*G X)/tiltMoment p d G)) =
          (fun X => ENNReal.ofReal (Real.exp ((-2*lambda)*particleSum phi X)/tiltMoment p d G)) := by
        funext X
        congr 3
        dsimp [G]
        ring
      have hmean : expect sigma (particleSum phi) =
          (∫ X, particleSum phi X*Real.exp (-2*lambda*particleSum phi X) ∂equilibriumLaw p d) /
            (∫ X, Real.exp (-2*lambda*particleSum phi X) ∂equilibriumLaw p d) := by
        unfold expect
        rw [hlaw, hdensity, hmoment]
        have hh := (normalized_tilt_integral (equilibriumLaw p d) _ hQ (-2*lambda)
          (tiltMoment p d G) hpos hiQexp).2
        rw [hmoment] at hh
        exact hh
      refine ⟨2*expect sigma (particleSum phi), ?_, ?_⟩
      · rw [hmean]
        exact hcalculus.2 lambda
      · linarith

end SFLean.Full.W.ACAL47
