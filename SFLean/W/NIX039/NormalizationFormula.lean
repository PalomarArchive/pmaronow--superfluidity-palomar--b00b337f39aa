module

public import SFLean.W.NIX039.Orthogonality
public import SFLean.W.NIX039.DerivativeProduct

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX039
open SFLean.Full.Operators SFLean.Full.Normal

set_option maxHeartbeats 1000000 in
theorem NormalizationFormulaAssemblyStatement_holds :
    SFLean.Full.Normal.NormalizationFormulaAssemblyStatement := by
  intro hm hn hr hw hfiber hu n L a ha he
  letI := singleLaw_finite L
  obtain ⟨hraw, Kr, hKr⟩ := hr n L a ha
  obtain ⟨horb, Ko, hKo⟩ := hw n L a ha he
  obtain ⟨Ks, hKs⟩ := massRoot_lipschitz hm hr n L a ha he
  have hrl : LipschitzWith Kr (fun Z => rawFunction n L a (project (n + 1) L Z)) := by
    simpa only [mul_one, Function.comp_def] using hKr.comp (project_lipschitz (n + 1) L)
  have hol : LipschitzWith Ko (fun Z => orbitalFunction n L a (project (n + 1) L Z)) := by
    simpa only [mul_one, Function.comp_def] using hKo.comp (project_lipschitz (n + 1) L)
  have hdata : ∀ᵐ Z ∂torusLaw (n + 1) L,
      DifferentiableAt ℝ (fun Y => rawFunction n L a (project (n + 1) L Y))
        (representative (n + 1) L Z) ∧
      DifferentiableAt ℝ (fun Y => orbitalFunction n L a (project (n + 1) L Y))
        (representative (n + 1) L Z) ∧
      (∀ p, rawGradient n L a p Z = torusDerivative (n + 1) L (rawFunction n L a) p Z) ∧
      (∀ p, orbitalGradient n L a p Z = torusDerivative (n + 1) L (orbitalFunction n L a) p Z) := by
    filter_upwards [ae_lift_differentiable hKr, ae_lift_differentiable hKo,
      weakGradient_eq_torusDerivative hu hrl hraw,
      weakGradient_eq_torusDerivative hu hol horb] with Z hZr hZo hGr hGo
    exact ⟨hZr, hZo, hGr, hGo⟩
  filter_upwards [ae_lift_differentiable hKs, ae_insert hdata,
    gradient_fiber_memLp hu hrl hraw, gradient_fiber_memLp hu hol horb,
    orbital_orthogonality hu hfiber hn hw n L a ha he] with X hXs hXd hXr hXo hXorth
  refine ⟨fun p => ⟨hXr p, hXo p⟩, ?_⟩
  have hφm : MemLp (fun y => (orbital n L a X y : ℂ)) 2 (singleLaw L) := by
    have hc : Continuous (fun y => orbitalFunction n L a (insert X y)) := by
      have hcons : Continuous (fun y : Torus L => insert X y) := by
        change Continuous (fun y : Torus L => Fin.cons
          (α := fun _ : Fin (n + 1) => Torus L) y X)
        exact Continuous.finCons (A := fun _ : Fin (n + 1) => Torus L)
          (continuous_id : Continuous (id : Torus L → Torus L))
          (continuous_const : Continuous (fun _ : Torus L => X))
      exact hKo.continuous.comp hcons
    simpa only [orbitalFunction_insert] using
      hc.memLp_of_hasCompactSupport (p := 2) (μ := singleLaw L)
        (HasCompactSupport.of_compactSpace _)
  have hunit : (∫ y, (orbital n L a X y : ℂ) * (orbital n L a X y : ℂ) ∂singleLaw L) = 1 := by
    simp_rw [← Complex.ofReal_mul]
    rw [integral_complex_ofReal]
    simp only [← pow_two, (hn n L a ha he X).2.1, Complex.ofReal_one]
  have hproduct (p : Direction (n + 1)) :
      ∀ᵐ y ∂singleLaw L, rawGradient n L a p (insert X y) =
        tailCoefficient (fun X => (Real.sqrt (orbitalMass n L a X) : ℂ)) p X *
          (orbital n L a X y : ℂ) +
        (Real.sqrt (orbitalMass n L a X) : ℂ) * orbitalGradient n L a p (insert X y) := by
    filter_upwards [hXd] with y hy
    have hp := raw_derivative_product hm n L a ha he X y hXs hy.1 hy.2.1 p
    rw [← hy.2.2.1 p, ← hy.2.2.2 p] at hp
    exact hp
  intro p
  have hi := hφm.integrable_mul (hXr p)
  refine ⟨hi, ?_⟩
  rcases p with ⟨i, c⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · filter_upwards [hproduct (0, c)] with y hy
    simp only [tailCoefficient, Fin.cases_zero, zero_mul, zero_add] at hy
    simpa only [Prod.fst, if_pos rfl, ite_true, mul_zero, sub_zero] using hy.symm
  · let d := tailCoefficient (fun X => (Real.sqrt (orbitalMass n L a X) : ℂ)) (j.succ, c) X
    have heq : (fun y => (orbital n L a X y : ℂ) * rawGradient n L a (j.succ, c) (insert X y))
        =ᵐ[singleLaw L] (fun y => d * ((orbital n L a X y : ℂ) * (orbital n L a X y : ℂ)) +
          (Real.sqrt (orbitalMass n L a X) : ℂ) *
            ((orbital n L a X y : ℂ) * orbitalGradient n L a (j.succ, c) (insert X y))) := by
      filter_upwards [hproduct (j.succ, c)] with y hy
      rw [hy]
      dsimp only [d]
      ring
    have hc : (∫ y, (orbital n L a X y : ℂ) *
        rawGradient n L a (j.succ, c) (insert X y) ∂singleLaw L) = d := by
      rw [integral_congr_ae heq]
      have hi₁ := (hφm.integrable_mul hφm).const_mul d
      have hi₂ := (hXorth (j, c)).1.const_mul (Real.sqrt (orbitalMass n L a X) : ℂ)
      change Integrable (fun y => d * ((orbital n L a X y : ℂ) * (orbital n L a X y : ℂ)))
        (singleLaw L) at hi₁
      change Integrable (fun y => (Real.sqrt (orbitalMass n L a X) : ℂ) *
        ((orbital n L a X y : ℂ) * orbitalGradient n L a (j.succ, c) (insert X y)))
        (singleLaw L) at hi₂
      rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul,
        hunit, (hXorth (j, c)).2]
      ring
    filter_upwards [hproduct (j.succ, c)] with y hy
    simp only [Prod.fst, Fin.succ_ne_zero, ite_false, hc]
    change rawGradient n L a (j.succ, c) (insert X y) =
      d * (orbital n L a X y : ℂ) + (Real.sqrt (orbitalMass n L a X) : ℂ) *
        orbitalGradient n L a (j.succ, c) (insert X y) at hy
    linear_combination -hy

end SFLean.Full.W.NIX039
