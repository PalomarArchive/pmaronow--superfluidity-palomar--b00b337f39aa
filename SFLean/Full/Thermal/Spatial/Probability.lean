module

public import SFLean.Full.Thermal.Spatial.Penalty
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Spatial
open Energy

def exponentialMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : X → ℝ) (lambda : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (lambda*Q x)) ∂μ

def ExponentialMarkovStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (Q : X → ℝ), Measurable Q →
    ∀ (E : Set X) (lambda a B : ℝ),
      (∀ x ∈ E, 0 ≤ lambda*(Q x-a)) →
      exponentialMoment μ Q lambda ≤ ENNReal.ofReal (Real.exp B) →
      μ E ≤ ENNReal.ofReal (Real.exp (B-lambda*a))

theorem exponentialMarkov : ExponentialMarkovStatement := by
  intro X m μ Q hQ E lambda a B hE hM
  have hf : Measurable (fun x => ENNReal.ofReal (Real.exp (lambda*(Q x-a)))) :=
    ((measurable_const.mul (hQ.sub_const a)).exp).ennreal_ofReal
  have hfirst : μ E ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (lambda*(Q x-a))) ∂μ := by
    apply meas_le_lintegral₀ hf.aemeasurable
    intro x hx
    exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (hE x hx))
  have hfun : (fun x => ENNReal.ofReal (Real.exp (lambda*(Q x-a)))) =
      (fun x => ENNReal.ofReal (Real.exp (-lambda*a)) * ENNReal.ofReal (Real.exp (lambda*Q x))) := by
    funext x
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  calc
    μ E ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (lambda*(Q x-a))) ∂μ := hfirst
    _ = ENNReal.ofReal (Real.exp (-lambda*a)) * exponentialMoment μ Q lambda := by
      rw [hfun, lintegral_const_mul _ ((hQ.const_mul lambda).exp.ennreal_ofReal)]
      rfl
    _ ≤ ENNReal.ofReal (Real.exp (-lambda*a)) * ENNReal.ofReal (Real.exp B) :=
      by gcongr
    _ = ENNReal.ofReal (Real.exp (B-lambda*a)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring

end SFLean.Full.Thermal.Spatial
