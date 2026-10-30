module

public import SFLean.W.THW076.Integrability
public import OAI.Analysis.HardSphere.Geometry.InnerClmRealRight

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW076

open Thermal.Energy Thermal.Spatial

theorem exp_memLp_top {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) :
    MemLp (fun X => (Real.exp (G X) : ℂ)) ∞ (configLaw g j) := by
  obtain ⟨_, _, ⟨L, hL⟩, M, hM⟩ := hG
  apply memLp_top_of_bound (hL.continuous.measurable.exp.complex_ofReal.aestronglyMeasurable)
    (Real.exp M)
  filter_upwards [] with X
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
    Real.exp_le_exp.mpr ((le_abs_self _).trans (hM X))

theorem exp_derivative_memLp_top {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (p : Direction j) :
    MemLp (fun X => ((Real.exp (G X) *
      fderiv ℝ G X (Pi.single p.1 (Pi.single p.2 1)) : ℝ) : ℂ)) ∞ (configLaw g j) := by
  obtain ⟨_, _, ⟨L, hL⟩, M, hM⟩ := hG
  have hm : Measurable (fun X => ((Real.exp (G X) *
      fderiv ℝ G X (Pi.single p.1 (Pi.single p.2 1)) : ℝ) : ℂ)) :=
    (hL.continuous.measurable.exp.mul (measurable_fderiv_apply_const ℝ G _)).complex_ofReal
  apply memLp_top_of_bound
    hm.aestronglyMeasurable (Real.exp M * L)
  filter_upwards [] with X
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
  apply mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hM X)))
    _ (norm_nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ ‖fderiv ℝ G X‖ * ‖Pi.single p.1 (Pi.single p.2 (1 : ℝ))‖ :=
      (fderiv ℝ G X).le_opNorm _
    _ ≤ L := by
      simpa only [Pi.norm_single, norm_one, mul_one] using
        norm_fderiv_le_of_lipschitz ℝ hL

def expOnScalar {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) : Scalar g j →L[ℂ] Scalar g j :=
  OAI.L2Multiplier.clm _ (exp_memLp_top hG)

def expDerivativeScalar {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (p : Direction j) : Scalar g j →L[ℂ] Scalar g j :=
  OAI.L2Multiplier.clm _ (exp_derivative_memLp_top hG p)

def expOnJet {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) : Jet g j →L[ℂ] Jet g j :=
  ((expOnScalar hG).comp (.fst ℂ _ _)).prod (.pi fun p =>
    (expOnScalar hG).comp ((ContinuousLinearMap.proj p).comp (.snd ℂ _ _)) +
    (expDerivativeScalar hG p).comp (.fst ℂ _ _))

theorem expOnScalar_coe {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Scalar g j) :
    expOnScalar hG u =ᵐ[configLaw g j] fun X => (Real.exp (G X) : ℂ) * u X :=
  OAI.L2Multiplier.coe_clm _ _ u

theorem expDerivativeScalar_coe {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (p : Direction j) (u : Scalar g j) :
    expDerivativeScalar hG p u =ᵐ[configLaw g j] fun X =>
      ((Real.exp (G X) * fderiv ℝ G X (Pi.single p.1 (Pi.single p.2 1)) : ℝ) : ℂ) * u X :=
  OAI.L2Multiplier.coe_clm _ _ u

@[simp] theorem expOnJet_fst {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Jet g j) :
    (expOnJet hG u).1 = expOnScalar hG u.1 := rfl

@[simp] theorem expOnJet_snd {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Jet g j) (p : Direction j) :
    (expOnJet hG u).2 p = expOnScalar hG (u.2 p) + expDerivativeScalar hG p u.1 := rfl

theorem expOnScalar_inner_right {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u v : Scalar g j) :
    inner ℂ u (expOnScalar hG v) = inner ℂ (expOnScalar hG u) v := by
  exact OAI.L2Multiplier.inner_clm_real_right _ _ (fun _ => Complex.conj_ofReal _) u v

theorem expOnScalar_derivative_comm {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (p : Direction j) (u : Scalar g j) :
    expOnScalar hG (expDerivativeScalar hG p u) =
      expDerivativeScalar hG p (expOnScalar hG u) := by
  exact OAI.L2Multiplier.clm_comm _ _ _ _ u

theorem exp_derivative_norm_sum {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Scalar g j) :
    (∑ p, ‖expDerivativeScalar hG p u‖^2) =
      ∫ X, gradientSq G X * Real.exp (2*G X) * ‖u X‖^2 ∂configLaw g j := by
  simp_rw [OAI.IndicatorStrong.norm_sq_integral]
  rw [← integral_finsetSum Finset.univ (fun p _ =>
    (Lp.memLp (expDerivativeScalar hG p u)).integrable_norm_pow (by norm_num))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun p => expDerivativeScalar_coe hG p u)] with X hX
  simp_rw [hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_pow, ← Real.exp_nat_mul]
  simp only [gradientSq, Real.norm_eq_abs, sq_abs, Finset.sum_mul, Nat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro p _
  ring

end SFLean.Full.W.THW076
