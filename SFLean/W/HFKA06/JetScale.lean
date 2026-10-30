module

public import SFLean.Full.Contrib.HFKA.Nodes
public import Mathlib

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped Topology BigOperators

namespace SFLean.Full.W.HFKA06

open Operators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

def jetScale (r : ι → ℝ) : FormJet H ι →L[ℂ] FormJet H ι :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun p : Option ι =>
      (p.elim (1 : ℂ) (fun i => (r i : ℂ))) •
        PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => H) p))

omit [Fintype ι] in
theorem jetScale_apply (r : ι → ℝ) (u : FormJet H ι) (p : Option ι) :
    (jetScale r u).ofLp p = (p.elim (1 : ℂ) (fun i => (r i : ℂ))) • u.ofLp p := rfl

omit [Fintype ι] in
theorem scalar_jetScale (r : ι → ℝ) (u : FormJet H ι) :
    scalar (jetScale r u) = scalar u := by
  simp [scalar, jetScale_apply]

omit [Fintype ι] in
theorem gradient_jetScale (r : ι → ℝ) (u : FormJet H ι) (i : ι) :
    gradient (jetScale r u) i = (r i : ℂ) • gradient u i := rfl

omit [Fintype ι] in
theorem jetScale_inverse (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (u : FormJet H ι) :
    jetScale (fun i => (r i)⁻¹) (jetScale r u) = u := by
  ext p
  cases p with
  | none => simp only [jetScale_apply, Option.elim_none, one_smul]
  | some i =>
    simp only [jetScale_apply, Option.elim_some, Complex.ofReal_inv, smul_smul]
    rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hr i)), one_smul]

def jetScaleEquiv (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) :
    FormJet H ι ≃L[ℂ] FormJet H ι where
  toLinearEquiv :=
    { (jetScale r : FormJet H ι →L[ℂ] FormJet H ι).toLinearMap with
      invFun := jetScale (fun i => (r i)⁻¹)
      left_inv := jetScale_inverse r hr
      right_inv := by
        intro u
        simpa using jetScale_inverse (fun i => (r i)⁻¹) (fun i => inv_ne_zero (hr i)) u }
  continuous_toFun := (jetScale r).continuous
  continuous_invFun := (jetScale (fun i => (r i)⁻¹)).continuous

theorem jetScale_norm_sq (κ : ι → ℝ) (hκ : ∀ i, 0 ≤ κ i) (u : FormJet H ι) :
    ‖jetScale (fun i => Real.sqrt (κ i)) u‖^2 =
      ‖scalar u‖^2 + ∑ i, κ i * ‖gradient u i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  simp only [jetScale_apply, Option.elim_none, one_smul, Option.elim_some,
    norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hκ _)]
  rfl

end SFLean.Full.W.HFKA06
