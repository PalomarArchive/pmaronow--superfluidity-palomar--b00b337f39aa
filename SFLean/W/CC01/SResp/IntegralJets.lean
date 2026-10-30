module

public import SFLean.W.OPW054.Rotation
public import SFLean.W.OPW055.DominatedC2Integral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.CC01.SResp
open SFLean.Full.Operators

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}

/-- The local domination contract also identifies both integral derivatives. -/
theorem integral_iteratedDeriv (g : ℝ → P → ℂ)
    (hreg : ∀ p, ContDiff ℝ 2 (fun x => g x p))
    (hdom : ∀ r : ℝ, 0 < r → ∃ M : P → ℝ, Integrable M μ ∧
      ∀ j : ℕ, j ≤ 2 → ∀ x ∈ Icc (-r) r,
        AEStronglyMeasurable (fun p => iteratedDeriv j (fun s => g s p) x) μ ∧
        ∀ᵐ p ∂μ, ‖iteratedDeriv j (fun s => g s p) x‖ ≤ M p)
    (j : ℕ) (hj : j < 2) (x : ℝ) :
    HasDerivAt (fun y => ∫ p, iteratedDeriv j (fun z => g z p) y ∂μ)
      (∫ p, iteratedDeriv (j + 1) (fun z => g z p) x ∂μ) x := by
  let r := |x| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hx : Icc (-r) r ∈ 𝓝 x := Icc_mem_nhds
    (by dsimp [r]; linarith [neg_abs_le x])
    (by dsimp [r]; linarith [le_abs_self x])
  obtain ⟨M, hM, hb⟩ := hdom r hr
  have hj' : j ≤ 2 := le_of_lt hj
  have hj1 : j + 1 ≤ 2 := hj
  have hc (p : P) : Continuous (fun y => iteratedDeriv (j + 1) (fun z => g z p) y) :=
    (hreg p).continuous_iteratedDeriv (j + 1) (by exact_mod_cast hj1)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le hx
    (mem_of_superset hx (fun y hy => (hb j hj' y hy).1))
    (hM.mono' (hb j hj' x (mem_of_mem_nhds hx)).1
      (hb j hj' x (mem_of_mem_nhds hx)).2)
    (hb (j + 1) hj1 x (mem_of_mem_nhds hx)).1
    (OPW055.ae_uniform_norm_le _ M _ hc (fun y hy => (hb (j + 1) hj1 y hy).2))
    hM ?_).2
  exact Eventually.of_forall (fun p y _ => by
    rw [iteratedDeriv_succ]
    exact ((hreg p).differentiable_iteratedDeriv j (by exact_mod_cast hj) y).hasDerivAt)

/-- First and second derivatives of the rotating path integral at zero. -/
theorem rotation_integral_jets [IsFiniteMeasure μ] {a b : P → ℝ}
    (ha : MemLp a 2 μ) (hb : Measurable b)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ p ∂μ, 0 ≤ b p ∧ b p ≤ C) :
    HasDerivAt (fun x => ∫ p, rotationPhase (a p) (b p) x ∂μ)
      (-Complex.I * Complex.ofReal (∫ p, a p ∂μ)) 0 ∧
    HasDerivAt (deriv (fun x => ∫ p, rotationPhase (a p) (b p) x ∂μ))
      (((∫ p, b p / 2 - a p ^ 2 ∂μ) : ℝ) : ℂ) 0 := by
  obtain ⟨hs, _, hd⟩ := OPW054.RotationDerivativeDominationStatement_holds
    μ a b (measure_ne_top _ _) ha hb hbound
  have hd0 (x : ℝ) := integral_iteratedDeriv _ hs hd 0 (by omega) x
  have hfirst : deriv (fun x => ∫ p, rotationPhase (a p) (b p) x ∂μ) =
      fun x => ∫ p, iteratedDeriv 1 (rotationPhase (a p) (b p)) x ∂μ := by
    funext x
    simpa only [iteratedDeriv_zero] using (hd0 x).deriv
  constructor
  · have h := hd0 0
    have hz (p : P) : iteratedDeriv 1 (rotationPhase (a p) (b p)) 0 =
        -Complex.I * Complex.ofReal (a p) := by
      rw [iteratedDeriv_one, OPW054.rotationPhase_deriv]
      simp [OPW054.rotationSlope, rotationPhase]
    simpa only [Nat.zero_add, iteratedDeriv_zero, hz,
      integral_const_mul, integral_complex_ofReal] using h
  · rw [hfirst]
    have h := integral_iteratedDeriv _ hs hd 1 (by omega) 0
    have he (p : P) : iteratedDeriv 2 (rotationPhase (a p) (b p)) 0 =
        ((b p / 2 - a p ^ 2 : ℝ) : ℂ) := by
      rw [OPW054.rotationPhase_iteratedDeriv_two]
      simp [OPW054.rotationSlope, rotationPhase, Complex.I_sq, mul_pow]
      ring
    simpa only [show 1 + 1 = (2 : ℕ) from rfl, he, integral_complex_ofReal] using h

/-- A positive real partition removes the linear area term and fixes the log curvature. -/
theorem scalar_log_curvature [IsFiniteMeasure μ] {a b : P → ℝ} (T : ℝ)
    (ha : MemLp a 2 μ) (hb : Measurable b)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ p ∂μ, 0 ≤ b p ∧ b p ≤ C)
    (Z : ℝ → ℝ) (hZ : ∀ x, 0 < Z x)
    (htrace : ∀ x, (Z x : ℂ) = ∫ p, rotationPhase (a p) (b p) x ∂μ) :
    (∫ p, a p ∂μ) = 0 ∧
    deriv (deriv (fun x => -T * Real.log (Z x))) 0 =
      T / Z 0 * (∫ p, a p ^ 2 - b p / 2 ∂μ) := by
  obtain ⟨hs, _, hd⟩ := OPW054.RotationDerivativeDominationStatement_holds
    μ a b (measure_ne_top _ _) ha hb hbound
  have hc := OPW055.contDiff_integral_of_local_domination _ hs hd
  have he : (fun x => ∫ p, rotationPhase (a p) (b p) x ∂μ) =
      fun x => (Z x : ℂ) := (funext htrace).symm
  have hcZ : ContDiff ℝ 2 Z := by
    have h := Complex.reCLM.contDiff.comp hc
    simpa only [he, Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using h
  have hdZ (x : ℝ) := (hcZ.differentiable (by norm_num) x).hasDerivAt
  obtain ⟨hfirst, hsecond⟩ := rotation_integral_jets ha hb hbound
  rw [he] at hfirst hsecond
  have hmean : (∫ p, a p ∂μ) = 0 := by
    have h := hfirst.unique ((hdZ 0).ofReal_comp)
    have hi := congrArg Complex.im h
    simpa using hi
  have hZ1 : HasDerivAt Z 0 0 := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hfirst
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re,
      Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im,
      Complex.I_im, Complex.ofReal_im, neg_zero, mul_zero, zero_mul, sub_zero] using h
  have hD : deriv (fun x => (Z x : ℂ)) = fun x => Complex.ofReal (deriv Z x) := by
    funext x
    exact ((hdZ x).ofReal_comp).deriv
  rw [hD] at hsecond
  have hZ2 : HasDerivAt (deriv Z) (∫ p, b p / 2 - a p ^ 2 ∂μ) 0 := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hsecond
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using h
  have hlog : deriv (fun x => -T * Real.log (Z x)) =
      fun x => -T * (deriv Z x / Z x) := by
    funext x
    exact (((hdZ x).log (hZ x).ne').const_mul (-T)).deriv
  refine ⟨hmean, ?_⟩
  rw [hlog]
  have hq : HasDerivAt (fun x => -T * (deriv Z x / Z x))
      (-T * (((∫ p, b p / 2 - a p ^ 2 ∂μ) * Z 0 - 0 * deriv Z 0) / (Z 0) ^ 2)) 0 := by
    convert ((hZ2.div hZ1 (hZ 0).ne').const_mul (-T)) using 1 <;> simp
  rw [hq.deriv]
  have hn : (∫ p, a p ^ 2 - b p / 2 ∂μ) =
      -(∫ p, b p / 2 - a p ^ 2 ∂μ) := by
    rw [← integral_neg]
    congr 1
    funext p
    ring
  rw [hn]
  field_simp [(hZ 0).ne']
  <;> ring

end SFLean.Full.W.CC01.SResp
