module

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the dimension-generic cube Rellich donor of SlowEquilibration,
-- derived from openai/math fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb.
-- Changes: explicit named measures, local namespace, and specific imports.
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology
namespace SFLean.Full.W.OPW020

/-- The standard Mathlib law on the real coordinate spaces used below. -/
abbrev standardLaw (α : Type*) [MeasureSpace α] : Measure α := MeasureTheory.volume

def coordPartial {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

lemma real_coordPartial_smooth {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    ContDiff ℝ ∞ (fun x => coordPartial f x i) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealIntegralSquare.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
lemma real_integral_square_le {X : Type*} [MeasurableSpace X] (mu : Measure X) [IsFiniteMeasure mu]
    (hm : 0 < mu.real univ) (f : X → ℝ) (hf : Integrable f mu)
    (hf2 : Integrable (fun x ↦ f x^2) mu) :
    (∫ x, f x ∂mu)^2 ≤ mu.real univ*(∫ x, f x^2 ∂mu) := by
  let m := mu.real univ
  let localIndex := ∫ x, f x ∂mu
  let q := localIndex/m
  have hq : m*q=localIndex := mul_div_cancel₀ localIndex hm.ne'
  have he : (fun x ↦ (f x-q)^2) = fun x ↦ (f x^2-(2*q)*f x)+q^2 := by
    funext x
    ring
  have hnonneg : 0 ≤ ∫ x, (f x-q)^2 ∂mu := integral_nonneg (fun x ↦ sq_nonneg (f x-q))
  have hsub : Integrable (fun x ↦ f x^2-(2*q)*f x) mu := hf2.sub (hf.const_mul _)
  rw [he,integral_add hsub (integrable_const _),
    integral_sub hf2 (hf.const_mul _),integral_const_mul,integral_const] at hnonneg
  change 0 ≤ (∫ x, f x^2 ∂mu)-(2*q)*localIndex+m*q^2 at hnonneg
  have hmul := mul_nonneg hm.le hnonneg
  have hpoly : m*((∫ x, f x^2 ∂mu)-(2*q)*localIndex+m*q^2) =
      m*(∫ x, f x^2 ∂mu)-localIndex^2 := by
    calc
      _ = m*(∫ x, f x^2 ∂mu)-2*(m*q)*localIndex+(m*q)^2 := by ring
      _ = _ := by rw [hq]; ring
  rw [hpoly] at hmul
  exact sub_nonneg.mp hmul

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealMeanSquareDecomposition.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
theorem real_mean_square_decomposition {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsFiniteMeasure mu] (hm : 0 < mu.real univ)
    (f : X → ℝ) (hf : Integrable f mu) (hf2 : Integrable (fun x ↦ f x^2) mu)
    (c : ℝ) :
    (∫ x, (f x-c)^2 ∂mu) =
      (∫ x, (f x-(∫ y, f y ∂mu)/mu.real univ)^2 ∂mu) +
        mu.real univ*((∫ y, f y ∂mu)/mu.real univ-c)^2 := by
  have hexpand (d : ℝ) : (∫ x, (f x-d)^2 ∂mu) =
      (∫ x, f x^2 ∂mu)-2*d*(∫ x, f x ∂mu)+mu.real univ*d^2 := by
    have he : (fun x ↦ (f x-d)^2) = fun x ↦ (f x^2-(2*d)*f x)+d^2 := by
      funext x; ring
    have hs : Integrable (fun x ↦ f x^2-(2*d)*f x) mu := hf2.sub (hf.const_mul _)
    rw [he,integral_add hs (integrable_const _),
      integral_sub hf2 (hf.const_mul (2*d)),integral_const_mul,integral_const]
    rfl
  rw [hexpand,hexpand]
  field_simp
  ring

theorem real_mean_square_contraction {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsFiniteMeasure mu] (hm : 0 < mu.real univ)
    (f : X → ℝ) (hf : Integrable f mu) (hf2 : Integrable (fun x ↦ f x^2) mu) :
    mu.real univ*((∫ x, f x ∂mu)/mu.real univ)^2 ≤ ∫ x, f x^2 ∂mu := by
  have h := real_integral_square_le mu hm f hf hf2
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    _ = (∫ x, f x ∂mu)^2 := by field_simp
    _ ≤ _ := by simpa [mul_comm] using h

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealFinCubeFubini.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
def realFinCube (n : ℕ) : Set (Fin n → ℝ) := univ.pi (fun _ ↦ Icc (-1:ℝ) 1)

lemma realFinCube_volume (n : ℕ) :
    ((standardLaw _) : Measure (Fin n → ℝ)).restrict (realFinCube n) =
      Measure.pi (fun _ : Fin n ↦ (standardLaw _).restrict (Icc (-1:ℝ) 1)) :=
  Measure.restrict_pi_pi _ _

lemma realFinCube_integrable (n : ℕ) (F : (Fin n → ℝ) → ℝ) (hF : Continuous F) :
    IntegrableOn F (realFinCube n) (standardLaw _) :=
  hF.continuousOn.integrableOn_compact (isCompact_univ_pi (fun _ ↦ isCompact_Icc))

theorem realFinCube_integral_succ (n : ℕ) (F : (Fin (n+1) → ℝ) → ℝ)
    (hF : Continuous F) :
    (∫ z in realFinCube (n+1), F z ∂standardLaw _) =
      ∫ t in Icc (-1:ℝ) 1, ∫ z in realFinCube n, F (Fin.cons t z) ∂standardLaw _ ∂standardLaw _ := by
  have hi := realFinCube_integrable (n+1) F hF
  rw [IntegrableOn,realFinCube_volume] at hi
  let μ := fun _ : Fin (n+1) ↦ (standardLaw _).restrict (Icc (-1:ℝ) 1)
  have hm := (measurePreserving_piFinSuccAbove μ 0).symm
  have hh := hm.integrable_comp_of_integrable hi
  have he := hm.integral_comp' F
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk,Fin.insertNth_zero] at hh he
  simp only [realFinCube_volume]
  exact he.symm.trans (integral_prod _ hh)

lemma realFinCube_integral_zero (F : (Fin 0 → ℝ) → ℝ) :
    (∫ z in realFinCube 0, F z ∂standardLaw _) = F Fin.elim0 := by
  have hs : realFinCube 0 = univ := by ext z; simp [realFinCube]
  rw [hs,Measure.restrict_univ,standardLaw,Measure.volume_pi_eq_dirac Fin.elim0,integral_dirac]

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealCubeL2EmbeddingLemmas.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
lemma realFinCube_isCompact (n : ℕ) : IsCompact (realFinCube n) :=
  isCompact_univ_pi (fun _ ↦ isCompact_Icc)

lemma realFinCube_mass (n : ℕ) :
    ((standardLaw _).restrict (realFinCube n)).real univ = (2:ℝ)^n := by
  rw [realFinCube_volume,Measure.real,Measure.pi_univ]
  norm_num

lemma real_interval_cube_integral_continuous (n : ℕ)
    (F : ℝ × (Fin n → ℝ) → ℝ) (hF : Continuous F) :
    Continuous (fun t ↦ ∫ z in realFinCube n, F (t,z) ∂standardLaw _) := by
  apply continuous_parametric_integral_of_continuous _ (realFinCube_isCompact n)
  exact hF

lemma real_cube_interval_integral_continuous (n : ℕ)
    (F : ℝ × (Fin n → ℝ) → ℝ) (hF : Continuous F) :
    Continuous (fun z ↦ ∫ t in Icc (-1:ℝ) 1, F (t,z) ∂standardLaw _) := by
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  exact hF.comp continuous_swap

lemma real_interval_cube_integral_swap (n : ℕ)
    (F : ℝ × (Fin n → ℝ) → ℝ) (hF : Continuous F) :
    (∫ t in Icc (-1:ℝ) 1, ∫ z in realFinCube n, F (t,z) ∂standardLaw _ ∂standardLaw _) =
      ∫ z in realFinCube n, ∫ t in Icc (-1:ℝ) 1, F (t,z) ∂standardLaw _ ∂standardLaw _ := by
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod (realFinCube_isCompact n))

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealFinCubeSlices.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
lemma real_finCons_smooth (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (n+1) → ℝ)) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa using (contDiff_fst : ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) ↦ p.1))
  · simpa [Function.comp_def] using (contDiff_apply ℝ ℝ j).comp
      (contDiff_snd : ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) ↦ p.2))

lemma real_finCube_slice_smooth (n : ℕ) (W : (Fin (n+1) → ℝ) → ℝ)
    (hW : ContDiff ℝ ∞ W) (t : ℝ) :
    ContDiff ℝ ∞ (fun z ↦ W (Fin.cons t z)) :=
  hW.comp ((real_finCons_smooth n).comp (contDiff_const.prodMk contDiff_id))

lemma real_finCube_line_smooth (n : ℕ) (W : (Fin (n+1) → ℝ) → ℝ)
    (hW : ContDiff ℝ ∞ W) (z : Fin n → ℝ) :
    ContDiff ℝ ∞ (fun t ↦ W (Fin.cons t z)) :=
  hW.comp ((real_finCons_smooth n).comp (contDiff_id.prodMk contDiff_const))

lemma real_coordPartial_eq_deriv_update (n : ℕ) (W : (Fin n → ℝ) → ℝ)
    (hW : ContDiff ℝ ∞ W) (z : Fin n → ℝ) (i : Fin n) :
    coordPartial W z i = deriv (fun t ↦ W (update z i t)) (z i) := by
  have hd := (hW.differentiable (by simp) (update z i (z i))).hasFDerivAt.comp_hasDerivAt
    (z i) (hasDerivAt_update z i (z i))
  simpa [coordPartial,Function.comp_def] using hd.deriv.symm

lemma real_finCube_slice_partial (n : ℕ) (W : (Fin (n+1) → ℝ) → ℝ)
    (hW : ContDiff ℝ ∞ W) (t : ℝ) (z : Fin n → ℝ) (i : Fin n) :
    coordPartial (fun y ↦ W (Fin.cons t y)) z i =
      coordPartial W (Fin.cons t z) i.succ := by
  rw [real_coordPartial_eq_deriv_update n _ (real_finCube_slice_smooth n W hW t),
    real_coordPartial_eq_deriv_update (n+1) W hW]
  have he (s : ℝ) : (Fin.cons t (update z i s) : Fin (n+1) → ℝ) =
      update (Fin.cons t z : Fin (n+1) → ℝ) i.succ s := by
    ext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp [Ne.symm (Fin.succ_ne_zero i)]
    · by_cases h : k=i
      · subst k; simp
      · simp [h]
  simp only [he,Fin.cons_succ]

lemma real_finCube_line_deriv (n : ℕ) (W : (Fin (n+1) → ℝ) → ℝ)
    (hW : ContDiff ℝ ∞ W) (t : ℝ) (z : Fin n → ℝ) :
    deriv (fun s ↦ W (Fin.cons s z)) t = coordPartial W (Fin.cons t z) 0 := by
  rw [real_coordPartial_eq_deriv_update (n+1) W hW]
  have he (s : ℝ) : update (Fin.cons t z : Fin (n+1) → ℝ) 0 s = Fin.cons s z := by
    ext j
    refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp
  simp only [he,Fin.cons_zero]

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealIntervalDerivativeControl.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
lemma real_interval_integral_square_le (f : ℝ → ℝ) (hf : Continuous f)
    {a b : ℝ} (hab : a < b) :
    (∫ x in Icc a b, f x ∂standardLaw _)^2 ≤ (b-a)*(∫ x in Icc a b, f x^2 ∂standardLaw _) := by
  have hm : ((standardLaw _).restrict (Icc a b)).real univ=b-a := by simp [hab.le]
  have hpos : 0 < ((standardLaw _).restrict (Icc a b)).real univ := by rw [hm]; linarith
  have h := real_integral_square_le ((standardLaw _).restrict (Icc a b)) hpos f
    hf.continuousOn.integrableOn_Icc (hf.pow 2).continuousOn.integrableOn_Icc
  rwa [hm] at h

lemma real_interval_derivative_control (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a < b) (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (f x-f y)^2 ≤ (b-a)*(∫ t in Icc a b, (deriv f t)^2 ∂standardLaw _) := by
  have hd : Continuous (fun t ↦ |deriv f t|) := (hf.continuous_deriv (by simp)).abs
  have hordered (c d : ℝ) (hc : c ∈ Icc a b) (hd' : d ∈ Icc a b) (hcd : c ≤ d) :
      |f d-f c| ≤ ∫ t in Icc a b, |deriv f t| ∂standardLaw _ := by
    have hh := norm_sub_le_integral_of_norm_deriv_le_of_le hcd hf.continuous.continuousOn
      (hf.differentiable (by simp)).differentiableOn
      (Filter.Eventually.of_forall (fun t _ ↦ by rw [Real.norm_eq_abs])) (hd.intervalIntegrable c d)
    rw [intervalIntegral.integral_of_le hcd] at hh
    have hmono : (∫ t in Ioc c d, |deriv f t| ∂standardLaw _) ≤ ∫ t in Icc a b, |deriv f t| ∂standardLaw _ := by
      apply setIntegral_mono_set hd.continuousOn.integrableOn_Icc
        (Filter.Eventually.of_forall (fun t ↦ abs_nonneg (deriv f t)))
      exact Filter.Eventually.of_forall (fun t ht ↦ ⟨hc.1.trans ht.1.le,ht.2.trans hd'.2⟩)
    exact (show |f d-f c| ≤ ∫ t in Ioc c d, |deriv f t| ∂standardLaw _ by simpa only [Real.norm_eq_abs] using hh).trans hmono
  have hvar : |f x-f y| ≤ ∫ t in Icc a b, |deriv f t| ∂standardLaw _ := by
    rcases le_total y x with h | h
    · exact hordered y x hy hx h
    · simpa only [abs_sub_comm] using hordered x y hx hy h
  have hsq := real_interval_integral_square_le (fun t ↦ |deriv f t|) hd hab
  simp only [sq_abs] at hsq
  have hn : 0 ≤ ∫ t in Icc a b, |deriv f t| ∂standardLaw _ := integral_nonneg (fun t ↦ abs_nonneg _)
  have hh := sq_le_sq₀ (abs_nonneg (f x-f y)) hn |>.mpr hvar
  rw [sq_abs] at hh
  exact hh.trans hsq

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealIntervalPoincare.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
theorem real_interval_poincare (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a < b) :
    (∫ x in Icc a b, (f x-(∫ y in Icc a b, f y ∂standardLaw _)/(b-a))^2 ∂standardLaw _) ≤
      (b-a)^2*(∫ x in Icc a b, (deriv f x)^2 ∂standardLaw _) := by
  let L := b-a
  let c := (∫ y in Icc a b, f y ∂standardLaw _)/L
  let D := ∫ x in Icc a b, (deriv f x)^2 ∂standardLaw _
  have hL : 0 < L := sub_pos.mpr hab
  have hm : ((standardLaw _).restrict (Icc a b)).real univ=L := by
    simp [hab.le,L]
  have hpt (x : ℝ) (hx : x ∈ Icc a b) : (f x-c)^2 ≤ L*D := by
    have hdiff : (∫ y in Icc a b, f x-f y ∂standardLaw _) = L*(f x-c) := by
      rw [integral_sub (integrable_const _) hf.continuous.continuousOn.integrableOn_Icc,integral_const]
      change ((standardLaw _).restrict (Icc a b)).real univ*f x-(∫ y in Icc a b, f y ∂standardLaw _) = L*(f x-c)
      rw [hm]
      dsimp [c]
      field_simp
    have hcs := real_interval_integral_square_le (fun y ↦ f x-f y) (continuous_const.sub hf.continuous) hab
    rw [hdiff] at hcs
    have hbound := setIntegral_mono_on (μ := (standardLaw _))
      ((continuous_const.sub hf.continuous).pow 2).continuousOn.integrableOn_Icc
      (integrable_const (L*D)) measurableSet_Icc
      (fun y hy ↦ real_interval_derivative_control f hf hab x y hx hy)
    rw [integral_const] at hbound
    change (∫ y in Icc a b, (f x-f y)^2 ∂standardLaw _) ≤ ((standardLaw _).restrict (Icc a b)).real univ*(L*D) at hbound
    rw [hm] at hbound
    have hh := hcs.trans (mul_le_mul_of_nonneg_left hbound hL.le)
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hL)).mp
    nlinarith [hh]
  have hfinal := setIntegral_mono_on (μ := (standardLaw _)) ((hf.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_Icc
    (integrable_const (L*D)) measurableSet_Icc hpt
  rw [integral_const] at hfinal
  change (∫ x in Icc a b, (f x-c)^2 ∂standardLaw _) ≤ ((standardLaw _).restrict (Icc a b)).real univ*(L*D) at hfinal
  rw [hm] at hfinal
  change (∫ x in Icc a b, (f x-c)^2 ∂standardLaw _) ≤ L^2*D
  nlinarith [hfinal]

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealCubeVarianceTensorization.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/

end SFLean.Full.W.OPW020
