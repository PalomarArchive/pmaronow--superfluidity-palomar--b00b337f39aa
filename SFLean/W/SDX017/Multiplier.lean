module

public import SFLean.Full.Thermal.Sandwich.Evolution
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

noncomputable section
set_option autoImplicit false
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.SDX017

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem MultiplierCalculusStatement_holds (A : H →L[ℂ] H) :
    MultiplierCalculusStatement A := by
  intro hA
  refine ⟨?_, ?_, ?_⟩
  · intro r s
    simpa [multiplier, Complex.ofReal_add, add_smul] using
      (NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
        ((Commute.refl A).smul_left (r : ℂ) |>.smul_right (s : ℂ))
        (by simp [NormedSpace.expSeries_radius_eq_top])
        (by simp [NormedSpace.expSeries_radius_eq_top])).symm
  · intro s
    exact ((IsSelfAdjoint.smul (by
      change star (s : ℂ) = (s : ℂ)
      simp) hA.isSelfAdjoint).exp).isSymmetric
  · intro a c s f
    have he := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A (a + c * s)
    have hc := (hasDerivAt_const s a).add ((hasDerivAt_id s).const_mul c)
    have hd := he.scomp s hc
    have hf := ((ContinuousLinearMap.apply ℂ H f).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hd
    have hm (r : ℝ) : multiplier A r = NormedSpace.exp (r • A) := by
      unfold multiplier
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r A]
      rfl
    have hcv (x : H) : (c : ℂ) • x = c • x :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) c x).symm
    simp only [hm, hcv]
    simpa only [Function.comp_def, Pi.add_apply, id_eq, zero_add, mul_one,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply,
      smul_apply, mul_apply_eq_comp] using hf

end SFLean.Full.W.SDX017
