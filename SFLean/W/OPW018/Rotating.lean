module

public import SFLean.Full.Operators.FormAssembly
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators
open SFLean.Full.Operators

namespace SFLean.Full.W.OPW018

theorem angularPair_eq_integral {N : ℕ} (n center : R3) (v u : ContainerJet N) :
    angularPair n center v u = ∫ X, angularIntegrand n center v u X ∂ambientLaw N := by
  by_cases h : Integrable (angularIntegrand n center v u) (ambientLaw N)
  · simp [angularPair, h]
  · simp [angularPair, h, integral_undef h]

theorem angularIntegrand_add_right {N : ℕ} (n center : R3)
    (v u w : ContainerJet N) :
    angularIntegrand n center v (u + w) =ᵐ[ambientLaw N]
      (fun X => angularIntegrand n center v u X + angularIntegrand n center v w X) := by
  have hg : ∀ᵐ X ∂ambientLaw N, ∀ p : Direction N,
      gradient (u + w) p X = gradient u p X + gradient w p X := by
    rw [ae_all_iff]
    intro p
    exact Lp.coeFn_add (gradient u p) (gradient w p)
  filter_upwards [hg] with X hX
  simp only [angularIntegrand, hX, mul_add, Finset.sum_add_distrib]

theorem angularPair_add_right {N : ℕ} (n center : R3) (v u w : ContainerJet N)
    (hu : Integrable (angularIntegrand n center v u) (ambientLaw N))
    (hw : Integrable (angularIntegrand n center v w) (ambientLaw N)) :
    angularPair n center v (u + w) = angularPair n center v u + angularPair n center v w := by
  simp only [angularPair_eq_integral]
  rw [integral_congr_ae (angularIntegrand_add_right n center v u w), integral_add hu hw]

theorem angularIntegrand_smul_right {N : ℕ} (n center : R3)
    (c : ℂ) (v u : ContainerJet N) :
    angularIntegrand n center v (c • u) =ᵐ[ambientLaw N]
      (fun X => c * angularIntegrand n center v u X) := by
  have hg : ∀ᵐ X ∂ambientLaw N, ∀ p : Direction N,
      gradient (c • u) p X = c * gradient u p X := by
    rw [ae_all_iff]
    intro p
    exact Lp.coeFn_smul c (gradient u p)
  filter_upwards [hg] with X hX
  simp only [angularIntegrand, hX]
  calc
    _ = star (scalar v X) * (∑ p : Direction N,
        c * (((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ) *
          (-Complex.I * gradient u p X))) := by
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem angularPair_smul_right {N : ℕ} (n center : R3)
    (c : ℂ) (v u : ContainerJet N) :
    angularPair n center v (c • u) = c * angularPair n center v u := by
  simp only [angularPair_eq_integral]
  rw [integral_congr_ae (angularIntegrand_smul_right n center c v u), integral_const_mul]

theorem rotatingPair_from_angular
    (hInt : ContainerAngularIntegrabilityStatement)
    (hSymm : ContainerAngularSymmetryStatement) : ContainerRotatingPairStatement := by
  intro N U a hopen hbounded n center ω
  have hk := kineticPairLaws (containerFormDomain N U a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    have hself := hSymm N U a hopen hbounded n center u u hu hu
    have him := congrArg Complex.im hself
    have hre : angularPair n center u u = ((angularPair n center u u).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp only [Complex.ofReal_im, Complex.star_def, Complex.conj_im] at *
        linarith
    rw [rotatingPair, hk.1 u hu, hre]
    simp only [rotating, Complex.ofReal_sub, Complex.ofReal_mul]
  · intro u hu v hv
    simp only [rotatingPair]
    rw [hk.2.1 u hu v hv, hSymm N U a hopen hbounded n center v u hv hu]
    simp
  · intro u hu v hv w hw
    rw [rotatingPair, hk.2.2.1 u hu v hv w hw,
      angularPair_add_right n center u v w
        (hInt N U a hbounded n center v u hv hu)
        (hInt N U a hbounded n center w u hw hu)]
    simp only [rotatingPair]
    ring
  · intro c u hu v hv
    rw [rotatingPair, hk.2.2.2 c u hu v hv, angularPair_smul_right]
    simp only [rotatingPair]
    ring

end SFLean.Full.W.OPW018
