module

public import SFLean.W.HFKA06.PeriodicCore
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

public import SFLean.W.UFK29.PeriodicCharacters
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff ComplexConjugate ENNReal
open Algebra Submodule

namespace SFLean.Full.W.UFK29

open Operators Contrib.BHYP

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)

def line (x : Periodic ι L) (i : ι) (t : AddCircle L.val) : Periodic ι L :=
  x + Pi.single i t

theorem line_continuous (i : ι) :
    Continuous (fun z : Periodic ι L × AddCircle L.val => line ι L z.1 i z.2) := by
  unfold line
  apply continuous_fst.add
  apply continuous_pi
  intro j
  by_cases hji : j = i
  · subst j
    simp only [Pi.single_eq_same]
    exact continuous_snd
  · simpa [Pi.single_apply, hji, eq_comm] using
      (continuous_const : Continuous (fun _ : Periodic ι L × AddCircle L.val =>
        (0 : AddCircle L.val)))

theorem periodicProject_add (x y : ι → ℝ) :
    periodicProject ι L (x + y) = periodicProject ι L x + periodicProject ι L y := by
  ext i
  simp [periodicProject]

theorem periodicProject_sub (x y : ι → ℝ) :
    periodicProject ι L (x - y) = periodicProject ι L x - periodicProject ι L y := by
  ext i
  simp [periodicProject]

theorem periodicProject_representative (x : Periodic ι L) :
    periodicProject ι L (periodicRepresentative ι L x) = x := by
  ext i
  simp [periodicProject, periodicRepresentative, AddCircle.coe_equivIco]

theorem liftFDeriv_eq {f : Periodic ι L → ℂ}
    (x y : ι → ℝ)
    (hxy : periodicProject ι L x = periodicProject ι L y) :
    fderiv ℝ (fun z => f (periodicProject ι L z)) x =
      fderiv ℝ (fun z => f (periodicProject ι L z)) y := by
  let F : (ι → ℝ) → ℂ := fun z => f (periodicProject ι L z)
  have hper : periodicProject ι L (y - x) = 0 := by
    rw [periodicProject_sub, hxy]
    simp
  have hfun : (fun z : ι → ℝ => F (z + (y - x))) = F := by
    funext z
    dsimp [F]
    rw [periodicProject_add, hper, add_zero]
  have hd := congrArg (fun g : (ι → ℝ) → ℂ => fderiv ℝ g x) hfun
  rw [fderiv_comp_add_right] at hd
  have hy : x + (y - x) = y := by abel
  rw [hy] at hd
  exact hd.symm

theorem line_lift_eq (x : Periodic ι L) (i : ι) (t : ℝ) :
    periodicProject ι L
      (periodicRepresentative ι L x + t • (Pi.single i (1 : ℝ))) =
        line ι L x i (t : AddCircle L.val) := by
  have hr := periodicProject_representative ι L x
  ext j
  by_cases hji : j = i
  · subst j
    have hrj := congrFun hr i
    simp only [periodicProject] at hrj
    simp [line, periodicProject, Pi.single_eq_same, hrj]
  · have hrj := congrFun hr j
    simp only [periodicProject] at hrj
    simp [line, periodicProject, Pi.single_eq_of_ne hji, hrj]

theorem line_hasDerivAt {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z)))
    (x : Periodic ι L) (i : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (line ι L x i (s : AddCircle L.val)))
      (periodicDerivative ι L f i (line ι L x i (t : AddCircle L.val))) t := by
  let e : ι → ℝ := Pi.single i 1
  let F : (ι → ℝ) → ℂ := fun z => f (periodicProject ι L z)
  have hcurve : HasDerivAt (fun s : ℝ => periodicRepresentative ι L x + s • e) e t := by
    have hs : HasDerivAt (fun s : ℝ => s • e) e t := by
      simpa using (hasDerivAt_id t).smul_const e
    simpa [e, add_comm] using hs.const_add (periodicRepresentative ι L x)
  have hF : HasFDerivAt F (fderiv ℝ F (periodicRepresentative ι L x + t • e))
      (periodicRepresentative ι L x + t • e) :=
    (hf.differentiable (by simp) (periodicRepresentative ι L x + t • e)).hasFDerivAt
  have hc := hF.comp_hasDerivAt t hcurve
  have hproj : periodicProject ι L (periodicRepresentative ι L x + t • e) =
      line ι L x i (t : AddCircle L.val) := by
    simpa [e] using line_lift_eq ι L x i t
  have hrep := periodicProject_representative ι L (line ι L x i (t : AddCircle L.val))
  have hder := liftFDeriv_eq (ι := ι) (L := L) (f := f)
    (periodicRepresentative ι L x + t • e)
    (periodicRepresentative ι L (line ι L x i (t : AddCircle L.val))) (hproj.trans hrep.symm)
  have hfun : (fun s : ℝ => F (periodicRepresentative ι L x + s • e)) =
      fun s : ℝ => f (line ι L x i (s : AddCircle L.val)) := by
    funext s
    exact congrArg f (line_lift_eq ι L x i s)
  change HasDerivAt (fun s : ℝ => F (periodicRepresentative ι L x + s • e)) _ _ at hc
  rw [hfun] at hc
  convert hc using 1
  change (fderiv ℝ F (periodicRepresentative ι L (line ι L x i (t : AddCircle L.val)))) e =
    (fderiv ℝ F (periodicRepresentative ι L x + t • e)) e
  exact congrArg (fun A => A e) hder.symm

theorem periodicRepresentative_measurable : Measurable (periodicRepresentative ι L) := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  apply measurable_pi_lambda
  intro i
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco L.val 0).measurable.comp (measurable_pi_apply i))

theorem circleLaw_real_univ : (Operators.circleLaw L).real Set.univ = L.val := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  rw [circleLaw_eq_volume L, Measure.real, AddCircle.measure_univ,
    ENNReal.toReal_ofReal L.property.le]

theorem periodicDerivative_integral_zero {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z))) (i : ι) :
    (∫ x, periodicDerivative ι L f i x ∂periodicLaw ι L) = 0 := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  letI : IsFiniteMeasure (periodicLaw ι L) := by
    rw [periodicLaw_eq_volume ι L]
    infer_instance
  letI : IsFiniteMeasure (Operators.circleLaw L) := by
    rw [circleLaw_eq_volume L]
    infer_instance
  let F : (ι → ℝ) → ℂ := fun z => f (periodicProject ι L z)
  let H : Periodic ι L → ℂ := periodicDerivative ι L f i
  let K : Set (ι → ℝ) := Set.univ.pi (fun _ : ι => Set.Icc (0 : ℝ) L.val)
  have hK : IsCompact K := isCompact_univ_pi (fun _ : ι => isCompact_Icc)
  have hD : Continuous (fun z : ι → ℝ => fderiv ℝ F z (Pi.single i (1 : ℝ))) := by
    exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  let B : ℝ := max C 0
  have hrepK (x : Periodic ι L) : periodicRepresentative ι L x ∈ K := by
    intro j _
    have hI := (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (x j)).property
    simpa [periodicRepresentative] using
      (show (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (x j)).val ∈
          Set.Icc (0 : ℝ) L.val from ⟨hI.1, by simpa only [zero_add] using hI.2.le⟩)
  have hbound (x : Periodic ι L) : ‖H x‖ ≤ B := by
    change ‖fderiv ℝ F (periodicRepresentative ι L x) (Pi.single i 1)‖ ≤ B
    exact (hC _ (hrepK x)).trans (le_max_left _ _)
  have hmeas : Measurable H := by
    change Measurable (fun x => fderiv ℝ F (periodicRepresentative ι L x) (Pi.single i 1))
    exact (measurable_fderiv_apply_const ℝ F _).comp (periodicRepresentative_measurable ι L)
  have hlineMeas : Measurable (fun z : AddCircle L.val × Periodic ι L =>
      H (line ι L z.2 i z.1)) := by
    exact hmeas.comp ((line_continuous ι L i).comp continuous_swap).measurable
  have hprod : Integrable (fun z : AddCircle L.val × Periodic ι L =>
      H (line ι L z.2 i z.1)) ((Operators.circleLaw L).prod (periodicLaw ι L)) := by
    exact Integrable.of_bound hlineMeas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z => hbound _)
  have hlineInt (x : Periodic ι L) :
      (∫ t, H (line ι L x i t) ∂Operators.circleLaw L) = 0 := by
    let G : ℝ → ℂ := fun s => f (line ι L x i (s : AddCircle L.val))
    have hpath : ContDiff ℝ 1 (fun s : ℝ =>
        periodicRepresentative ι L x + s • (Pi.single i (1 : ℝ))) := by
      fun_prop
    have hG : ContDiff ℝ 1 G := by
      have htop : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
      have hh := (hf.of_le htop).comp hpath
      have he : (fun s : ℝ => f (periodicProject ι L
          (periodicRepresentative ι L x + s • (Pi.single i (1 : ℝ))))) = G := by
        funext s
        exact congrArg f (line_lift_eq ι L x i s)
      have hcont : ContDiff ℝ 1 (fun s : ℝ => f (periodicProject ι L
          (periodicRepresentative ι L x + s • (Pi.single i (1 : ℝ))))) := by
        simpa only [Function.comp_def] using hh
      rw [he] at hcont
      exact hcont
    have hFTC := intervalIntegral.integral_deriv_of_contDiffOn_Icc
      hG.contDiffOn L.property.le
    have hderiv (s : ℝ) : deriv G s = H (line ι L x i (s : AddCircle L.val)) := by
      exact (line_hasDerivAt ι L hf x i s).deriv
    have hI : (∫ s in (0 : ℝ)..L.val, H (line ι L x i (s : AddCircle L.val))) = 0 := by
      calc
        _ = ∫ s in (0 : ℝ)..L.val, deriv G s := by
          apply intervalIntegral.integral_congr
          intro s hs
          exact (hderiv s).symm
        _ = G L.val - G 0 := hFTC
        _ = 0 := by simp [G, line, AddCircle.coe_period]
    rw [circleLaw_eq_volume L]
    rw [← AddCircle.intervalIntegral_preimage L.val 0]
    simpa only [zero_add] using hI
  letI : (periodicLaw ι L).IsAddHaarMeasure := by
    rw [periodicLaw_eq_volume ι L]
    exact Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite
  letI : (periodicLaw ι L).IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant
  have hshift (t : AddCircle L.val) :
      (∫ x, H (line ι L x i t) ∂periodicLaw ι L) = ∫ x, H x ∂periodicLaw ι L := by
    simpa [line] using integral_add_right_eq_self H (Pi.single i t)
  let Q : AddCircle L.val → Periodic ι L → ℂ := fun t x => H (line ι L x i t)
  have hprod' : Integrable (Function.uncurry Q)
      ((Operators.circleLaw L).prod (periodicLaw ι L)) := by
    change Integrable (fun z : AddCircle L.val × Periodic ι L =>
      H (line ι L z.2 i z.1)) _
    exact hprod
  have hswap := integral_integral_swap (f := Q) hprod'
  have hzero : (∫ t, (∫ x, H (line ι L x i t) ∂periodicLaw ι L)
      ∂Operators.circleLaw L) =
      ∫ x, (∫ t, H (line ι L x i t) ∂Operators.circleLaw L) ∂periodicLaw ι L := hswap
  have hzero' : (∫ t, (∫ x, H (line ι L x i t) ∂periodicLaw ι L)
      ∂Operators.circleLaw L) = 0 := by
    rw [hzero]
    simp_rw [hlineInt]
    simp
  have hmass : (∫ t, (1 : ℂ) ∂Operators.circleLaw L) = (L.val : ℂ) := by
    rw [integral_const, circleLaw_real_univ L]
    simp [smul_eq_mul]
  have hmul : (L.val : ℂ) * (∫ x, H x ∂periodicLaw ι L) = 0 := by
    calc
      _ = ∫ t, (∫ x, H (line ι L x i t) ∂periodicLaw ι L) ∂Operators.circleLaw L := by
        rw [show (fun t : AddCircle L.val =>
          (∫ x, H (line ι L x i t) ∂periodicLaw ι L)) = fun _ =>
            ∫ x, H x ∂periodicLaw ι L from funext hshift]
        rw [integral_const]
        simp [smul_eq_mul, ← hmass]
      _ = 0 := hzero'
  exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr L.property.ne')

def frequencyFactor (n : ℤ) : ℂ := 2 * Real.pi * Complex.I * n / L.val

theorem character_lift_contDiff (k : ι → ℤ) :
    ContDiff ℝ ∞ (fun z : ι → ℝ => character ι L k (periodicProject ι L z)) := by
  simp only [character, periodicProject, fourier_coe_apply]
  apply contDiff_prod
  intro i hi
  have hcoord : ContDiff ℝ ∞ (fun z : ι → ℝ => (z i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
  fun_prop (disch := assumption)

theorem character_line (k : ι → ℤ) (x : Periodic ι L) (i : ι)
    (t : AddCircle L.val) :
    character ι L k (line ι L x i t) =
      character ι L k x * fourier (k i) t := by
  change (∏ j, fourier (k j) (x j + (Pi.single i t : ι → AddCircle L.val) j)) =
    (∏ j, fourier (k j) (x j)) * fourier (k i) t
  calc
    ∏ j, fourier (k j) (x j + (Pi.single i t : ι → AddCircle L.val) j) =
        ∏ j, fourier (k j) (x j) * fourier (k j) ((Pi.single i t : ι → AddCircle L.val) j) := by
      apply Finset.prod_congr rfl
      intro j hj
      by_cases hji : j = i
      · subst j
        simp only [Pi.single_eq_same]
        simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add]
        simp
      · simp [Pi.single_eq_of_ne hji]
    _ = (∏ j, fourier (k j) (x j)) * fourier (k i) t := by
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single i]
      · simp
      · intro j hj hne
        simp [Pi.single_eq_of_ne hne]
      · simp

theorem periodicDerivative_character (k : ι → ℤ) (x : Periodic ι L) (i : ι) :
    periodicDerivative ι L (character ι L k) i x =
      frequencyFactor L (k i) * character ι L k x := by
  let f := character ι L k
  have hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z)) := by
    exact character_lift_contDiff ι L k
  have hleft := line_hasDerivAt ι L hf x i 0
  have hformula : (fun s : ℝ => f (line ι L x i (s : AddCircle L.val))) =
      fun s : ℝ => f x * fourier (k i) (s : AddCircle L.val) := by
    funext s
    exact character_line ι L k x i (s : AddCircle L.val)
  rw [hformula] at hleft
  have hright := (hasDerivAt_fourier L.val (k i) 0).const_mul (f x)
  have hder := hleft.unique hright
  simpa [frequencyFactor, f, line, mul_comm, mul_left_comm, mul_assoc] using hder

end SFLean.Full.W.UFK29
