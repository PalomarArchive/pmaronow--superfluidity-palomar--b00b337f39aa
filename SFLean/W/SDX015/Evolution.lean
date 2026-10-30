module

public import SFLean.Full.Thermal.Sandwich.Evolution
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace SFLean.Full.W.SDX015

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem multiplier_zero (A : H →L[ℂ] H) : multiplier A 0 = 1 := by
  simp [multiplier, NormedSpace.exp_zero]

theorem multiplier_operator_hasDerivAt (A : H →L[ℂ] H) (a c s : ℝ) :
    HasDerivAt (fun t => multiplier A (a + c * t))
      (c • (A * multiplier A (a + c * s))) s := by
  have h := (hasDerivAt_exp_smul_const' A (a + c * s)).scomp s
    ((hasDerivAt_const s a).add ((hasDerivAt_id s).const_mul c))
  have he (t : ℝ) : (t : ℂ) • A = t • A := by
    ext f
    rfl
  simpa only [multiplier, he, Function.comp_def, Pi.add_apply, mul_one, zero_add,
    id_eq] using h

theorem multiplier_apply_hasDerivAt (A : H →L[ℂ] H) (a c s : ℝ)
    (f : ℝ → H) (f' : H) (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t => multiplier A (a + c * t) (f t))
      (c • A (multiplier A (a + c * s) (f s)) + multiplier A (a + c * s) f') s := by
  have hm := multiplier_operator_hasDerivAt A a c s
  have hr := (ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hm
  simpa using hr.clm_apply hf

omit [CompleteSpace H] in
theorem norm_sq_hasDerivAt (f : ℝ → H) (f' : H) (s : ℝ) (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * (inner ℂ (f s) f').re) s := by
  have hi := hf.inner ℂ hf
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hi
  have hsym : (inner ℂ f' (f s)).re = (inner ℂ (f s) f').re :=
    inner_re_symm (𝕜 := ℂ) _ _
  simpa [Function.comp_def, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K,
    ← Complex.ofReal_pow, hsym, two_mul] using hr

theorem FormEvolutionDerivativeStatement_holds (S : SandwichData H I) :
    SFLean.Full.Thermal.Sandwich.FormEvolutionDerivativeStatement S := by
  intro haction hsmoothing hpair hcalculus hS s hs f₀
  have hregular := hS.2.1
  obtain ⟨hmul, hsym, _⟩ := hcalculus hS.2.2.2.1
  let a := -1 + 2 * s / S.time
  let g₀ := multiplier S.A 1 f₀
  let u := heat S.base s g₀
  let f := evolution S s f₀
  have hf : f = multiplier S.A a u := rfl
  obtain ⟨huOp, huForm, huD⟩ := hsmoothing haction hregular s hs.1 g₀
  have hproduct := multiplier_apply_hasDerivAt S.A (-1) (2 / S.time) s
    (fun t => heat S.base t g₀) (-generator S.base u) huD
  have hdf : HasDerivAt (fun t => evolution S t f₀)
      ((2 / S.time) • S.A f - multiplier S.A a (generator S.base u)) s := by
    simpa [evolution, g₀, u, f, a, div_mul_eq_mul_div, sub_eq_add_neg] using hproduct
  have hfForm : f ∈ formDomain S.base := by
    rw [hf]
    exact hS.2.2.2.2.2.1.1 a u huForm
  have hafForm : multiplier S.A a f ∈ formDomain S.base :=
    hS.2.2.2.2.2.1.1 a f hfForm
  have hinverse : multiplier S.A (-a) f = u := by
    rw [hf]
    change (multiplier S.A (-a) * multiplier S.A a) u = u
    rw [hmul, neg_add_cancel, multiplier_zero]
    rfl
  have hpairing : inner ℂ f (multiplier S.A a (generator S.base u)) =
      formPair S.base (multiplier S.A a f) u :=
    ((hsym a).apply_clm f (generator S.base u)).symm.trans
      (hpair hregular _ hafForm u huOp).2
  refine ⟨2 * (inner ℂ f ((2 / S.time) • S.A f -
    multiplier S.A a (generator S.base u))).re, norm_sq_hasDerivAt _ _ _ hdf, ?_⟩
  have hneg : 1 - 2 * s / S.time = -a := by dsimp [a]; ring
  change (2 * (inner ℂ f (((2 / S.time : ℝ) : ℂ) • S.A f -
    multiplier S.A a (generator S.base u))).re) / 2 =
      (2 / S.time) * (inner ℂ f (S.A f)).re -
        (formPair S.base (multiplier S.A a f)
          (multiplier S.A (1 - 2 * s / S.time) f)).re
  rw [hneg, hinverse, inner_sub_right, inner_smul_right, hpairing]
  simp [Complex.mul_re]

end SFLean.Full.W.SDX015
