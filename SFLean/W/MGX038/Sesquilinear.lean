module

public import SFLean.Full.Magnetic.FormNodes
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.MGX038

open SFLean.Full.Magnetic

theorem lp_combination_ae (p : Problem) (f g : Hilbert p) (a b : ℂ) :
    ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      (a • f + b • g) X = a * f X + b * g X := by
  filter_upwards [Lp.coeFn_add (a • f) (b • g),
    Lp.coeFn_smul a f, Lp.coeFn_smul b g] with X hadd ha hb
  rw [hadd, Pi.add_apply, ha, hb]
  rfl

theorem magneticIntegrand_hermitian (p : Problem) (v u : Jet p) (X : State p) :
    magneticIntegrand p v u X = star (magneticIntegrand p u v X) := by
  unfold magneticIntegrand
  rw [star_add, star_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro d _
    rw [star_mul, star_star]
  · have hr : star (p.potential X : ℂ) = (p.potential X : ℂ) := by simp
    simp only [star_mul, star_star, hr]
    ring

theorem magneticIntegrand_combination_ae (p : Problem) (v u w : Jet p) (a b : ℂ) :
    ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      magneticIntegrand p v (a • u + b • w) X =
        a * magneticIntegrand p v u X + b * magneticIntegrand p v w X := by
  have hs : ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      Operators.scalar (a • u + b • w) X =
        a * Operators.scalar u X + b * Operators.scalar w X :=
    lp_combination_ae p (Operators.scalar u) (Operators.scalar w) a b
  have hg : ∀ d : SFLean.Full.Defs.Paths.Direction p.N,
      ∀ᵐ X ∂Operators.torusLaw p.N p.M,
        Operators.gradient (a • u + b • w) d X =
          a * Operators.gradient u d X + b * Operators.gradient w d X :=
    fun d => lp_combination_ae p (Operators.gradient u d) (Operators.gradient w d) a b
  filter_upwards [hs, ae_all_iff.mpr hg] with X hs hg
  unfold magneticIntegrand
  simp_rw [hg, hs]
  rw [mul_add a, mul_add b, add_add_add_comm]
  congr 1
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  · ring

theorem magneticPair_hermitian (p : Problem) (v u : Jet p) :
    magneticPair p v u = star (magneticPair p u v) := by
  unfold magneticPair
  calc
    _ = ∫ X, star (magneticIntegrand p u v X) ∂Operators.torusLaw p.N p.M :=
      integral_congr_ae (Filter.Eventually.of_forall (magneticIntegrand_hermitian p v u))
    _ = _ := integral_conj

theorem magneticPair_combination (p : Problem) (v u w : Jet p) (a b : ℂ)
    (hu : Integrable (magneticIntegrand p v u) (Operators.torusLaw p.N p.M))
    (hw : Integrable (magneticIntegrand p v w) (Operators.torusLaw p.N p.M)) :
    magneticPair p v (a • u + b • w) =
      a * magneticPair p v u + b * magneticPair p v w := by
  unfold magneticPair
  calc
    _ = ∫ X, a * magneticIntegrand p v u X + b * magneticIntegrand p v w X
        ∂Operators.torusLaw p.N p.M :=
      integral_congr_ae (magneticIntegrand_combination_ae p v u w a b)
    _ = _ := by rw [integral_add (hu.const_mul a) (hw.const_mul b),
      integral_const_mul, integral_const_mul]

theorem shiftedPair_hermitian (p : Problem) (v u : Jet p) :
    shiftedPair p v u = star (shiftedPair p u v) := by
  unfold shiftedPair
  rw [magneticPair_hermitian p v u, star_add, star_mul]
  have hc : star ((shift p + 1 : ℝ) : ℂ) = ((shift p + 1 : ℝ) : ℂ) := by simp
  have hi : star (inner ℂ (Operators.scalar u) (Operators.scalar v)) =
      inner ℂ (Operators.scalar v) (Operators.scalar u) := inner_conj_symm _ _
  rw [hc, hi, mul_comm]

theorem shiftedPair_combination (p : Problem) (v u w : Jet p) (a b : ℂ)
    (hu : Integrable (magneticIntegrand p v u) (Operators.torusLaw p.N p.M))
    (hw : Integrable (magneticIntegrand p v w) (Operators.torusLaw p.N p.M)) :
    shiftedPair p v (a • u + b • w) =
      a * shiftedPair p v u + b * shiftedPair p v w := by
  have hs : Operators.scalar (a • u + b • w) =
      a • Operators.scalar u + b • Operators.scalar w := rfl
  simp only [shiftedPair, magneticPair_combination p v u w a b hu hw,
    hs, inner_add_right, inner_smul_right]
  ring

theorem N14SesquilinearStatement_holds : SFLean.Full.Magnetic.N14SesquilinearStatement := by
  intro hInt p hp
  constructor
  · intro u _ v _
    exact shiftedPair_hermitian p v u
  · intro v hv u hu w hw a b
    exact shiftedPair_combination p v u w a b (hInt p hp v hv u hu) (hInt p hp v hv w hw)

end SFLean.Full.W.MGX038
