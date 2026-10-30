module

public import SFLean.Full.Magnetic.FormNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW007.TorusInjective
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine
public import OAI.Analysis.HardSphere.Geometry.ConfigurationPath
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate

namespace SFLean.Full.W.MGX042
open SFLean.Full.Defs
open SFLean.Full.Operators
open SFLean.Full.Operators.Fix.Reuse.OPW007

theorem torus_continuous {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => f (project N L Y))) : Continuous f :=
  OAI.HardSphere.continuous_of_continuous_lift hf.continuous

theorem torus_partial_smooth {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => f (project N L Y))) (d : Direction N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => torusDerivative N L f d (project N L Y)) := by
  change ContDiff ℝ _ (fun Y => OAI.HardSphere.coordDerivative N L f d
    (OAI.HardSphere.project N L Y))
  simp_rw [OAI.HardSphere.coordDerivative_project]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem torus_finite (N : ℕ) (L : Length) : IsFiniteMeasure (torusLaw N L) := by
  rw [torusLaw_eq_donor]
  infer_instance

theorem smooth_memLp {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => f (project N L Y))) : MemLp f 2 (torusLaw N L) := by
  rw [torusLaw_eq_donor]
  exact (torus_continuous hf).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem torus_add_integral (N : ℕ) (L : Length)
    (f : Configuration N L → ℂ) (Y : Configuration N L) :
    (∫ X, f (X + Y) ∂torusLaw N L) = ∫ X, f X ∂torusLaw N L := by
  letI : IsFiniteMeasure (circleLaw L) := by rw [circleLaw_eq_donor]; infer_instance
  letI : (circleLaw L).IsAddLeftInvariant := by
    rw [circleLaw_eq_donor]
    infer_instance
  letI : (Measure.pi (fun _ : Fin 3 => circleLaw L)).IsAddLeftInvariant :=
    Measure.pi.isAddLeftInvariant _
  letI : (torusLaw N L).IsAddLeftInvariant := Measure.pi.isAddLeftInvariant _
  letI : (torusLaw N L).IsAddRightInvariant :=
    IsAddLeftInvariant.isAddRightInvariant
  exact integral_add_right_eq_self f Y

theorem weighted_integral_derivative {N : ℕ} {L : Length}
    (c : Configuration N L → ℂ) (hc : Measurable c)
    (B : ℝ) (hB : ∀ X, ‖c X‖ ≤ B) (d : Direction N)
    (hline : ∀ X t, c (OAI.HardSphere.coordinateLine X d t) = c X)
    {f : Configuration N L → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => f (project N L Y))) :
    (∫ X, c X * torusDerivative N L f d X ∂torusLaw N L) = 0 := by
  letI := torus_finite N L
  letI : IsFiniteMeasure (circleLaw L) := by rw [circleLaw_eq_donor]; infer_instance
  have hcont : Continuous (fun z : AddCircle L.val × Configuration N L =>
      torusDerivative N L f d (OAI.HardSphere.coordinateLine z.2 d z.1)) := by
    apply (OAI.HardSphere.continuous_coordDerivative hf d).comp
    unfold OAI.HardSphere.coordinateLine
    apply Continuous.add continuous_snd
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hi : i = d.1 <;> by_cases hj : j = d.2 <;>
      simp [hi, hj, continuous_const, continuous_fst]
  have hint : Integrable (fun z : AddCircle L.val × Configuration N L =>
      c z.2 * torusDerivative N L f d (OAI.HardSphere.coordinateLine z.2 d z.1))
      ((circleLaw L).prod (torusLaw N L)) :=
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).bdd_mul
      (hc.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun z => hB z.2)
  have hswap := integral_integral_swap
    (f := fun t X => c X * torusDerivative N L f d
      (OAI.HardSphere.coordinateLine X d t)) hint
  have hz (X : Configuration N L) :
      (∫ t, c X * torusDerivative N L f d (OAI.HardSphere.coordinateLine X d t)
        ∂circleLaw L) = 0 := by
    rw [integral_const_mul, circleLaw_eq_donor]
    change c X * (∫ t, OAI.HardSphere.coordDerivative N L f d
      (OAI.HardSphere.coordinateLine X d t) ∂(MeasureSpace.volume : Measure (AddCircle L.val))) = 0
    rw [OAI.HardSphere.integral_partial_coordinateLine hf, mul_zero]
  have ht (t : AddCircle L.val) :
      (∫ X, c X * torusDerivative N L f d (OAI.HardSphere.coordinateLine X d t)
        ∂torusLaw N L) = ∫ X, c X * torusDerivative N L f d X ∂torusLaw N L := by
    calc
      _ = ∫ X, c (OAI.HardSphere.coordinateLine X d t) * torusDerivative N L f d
          (OAI.HardSphere.coordinateLine X d t) ∂torusLaw N L := by
        apply integral_congr_ae
        exact Eventually.of_forall fun X => by dsimp only; rw [hline]
      _ = _ := torus_add_integral N L (fun X => c X * torusDerivative N L f d X)
        (Pi.single d.1 (Pi.single d.2 t))
  simp_rw [ht, hz] at hswap
  have hmass : (circleLaw L).real univ = L.val := by
    rw [circleLaw_eq_donor, Measure.real, AddCircle.measure_univ,
      ENNReal.toReal_ofReal L.property.le]
  simp only [integral_zero, integral_const, hmass, Complex.real_smul] at hswap
  exact (mul_eq_zero.mp hswap).resolve_left (Complex.ofReal_ne_zero.mpr L.property.ne')

theorem weighted_smooth_ibp {N : ℕ} {L : Length}
    (c : Configuration N L → ℂ) (hc : Measurable c)
    (B : ℝ) (hB : ∀ X, ‖c X‖ ≤ B) (d : Direction N)
    (hline : ∀ X t, c (OAI.HardSphere.coordinateLine X d t) = c X)
    {f g : Configuration N L → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => f (project N L Y)))
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => g (project N L Y))) :
    (∫ X, c X * star (f X) * torusDerivative N L g d X ∂torusLaw N L) +
      (∫ X, c X * star (torusDerivative N L f d X) * g X ∂torusLaw N L) = 0 := by
  letI := torus_finite N L
  have hconj := Complex.conjCLE.contDiff.comp hf
  have h := weighted_integral_derivative c hc B hB d hline
    (f := (fun X => conj (f X)) * g) (hconj.mul hg)
  change (∫ X, c X * OAI.HardSphere.coordDerivative N L
    ((fun X => conj (f X)) * g) d X ∂torusLaw N L) = 0 at h
  rw [OAI.HardSphere.coordDerivative_mul (hconj.differentiable (by simp))
    (hg.differentiable (by simp)),
    OAI.HardSphere.coordDerivative_conj (hf.differentiable (by simp))] at h
  have h₁ : Integrable (fun X => c X * star (f X) * torusDerivative N L g d X)
      (torusLaw N L) := by
    simpa only [mul_assoc, Pi.mul_apply] using
      (((torus_continuous hf).star.mul (torus_continuous (torus_partial_smooth hg d))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).bdd_mul
          hc.aestronglyMeasurable (Eventually.of_forall hB)
  have h₂ : Integrable (fun X => c X * star (torusDerivative N L f d X) * g X)
      (torusLaw N L) := by
    simpa only [mul_assoc, Pi.mul_apply] using
      (((torus_continuous (torus_partial_smooth hf d)).star.mul (torus_continuous hg)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).bdd_mul
          hc.aestronglyMeasurable (Eventually.of_forall hB)
  rw [← integral_add h₁ h₂]
  convert h using 1
  congr 1
  funext X
  change c X * star (f X) * torusDerivative N L g d X +
    c X * star (torusDerivative N L f d X) * g X =
      c X * (star (f X) * torusDerivative N L g d X +
        g X * star (torusDerivative N L f d X))
  ring

end SFLean.Full.W.MGX042
