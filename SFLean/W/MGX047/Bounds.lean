module

public import SFLean.W.MGX047.Measurability

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX047
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem abs_freePotential_le {p : Problem} (hp : Valid p) (t : ℝ) (X : State p)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) :
    |freePotential p t X w| ≤ |t| * p.bound := by
  letI := probability_timeLaw
  have h := norm_integral_le_of_norm_le_const (μ := timeLaw)
    (f := fun s => p.potential
      (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w s)))
    (C := p.bound) (Filter.Eventually.of_forall fun s => hp.2.2.2.2.2.1 _)
  simpa only [freePotential, abs_mul, Real.norm_eq_abs, probReal_univ, mul_one]
    using mul_le_mul_of_nonneg_left h (abs_nonneg t)

theorem norm_freeMultiplier_le {p : Problem} (hp : Valid p) (t : ℝ) (X : State p)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) :
    ‖Complex.exp (-Complex.I * (freePhase p t X w : ℂ) -
      (freePotential p t X w : ℂ))‖ ≤ Real.exp (|t| * p.bound) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simpa using (neg_le_abs (freePotential p t X w)).trans
    (abs_freePotential_le hp t X w)

theorem norm_freeAverage_le {p : Problem} (hp : Valid p) {f : State p → ℂ}
    {B : ℝ} (hf : ∀ X, ‖f X‖ ≤ B) (t : ℝ) (X : State p) :
    ‖freeAverage p t f X‖ ≤ Real.exp (|t| * p.bound) * B := by
  letI := probability_coordinateWiener p.N
  have hB : 0 ≤ B := (norm_nonneg (f X)).trans (hf X)
  have h := norm_integral_le_of_norm_le_const (μ := coordinateWiener p.N)
    (f := fun w => Complex.exp (-Complex.I * (freePhase p t X w : ℂ) -
      (freePotential p t X w : ℂ)) *
      f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime)))
    (C := Real.exp (|t| * p.bound) * B) ?_
  · simpa only [freeAverage, probReal_univ, mul_one] using h
  · filter_upwards [] with w
    rw [norm_mul]
    exact mul_le_mul (norm_freeMultiplier_le hp t X w) (hf _)
      (norm_nonneg _) (Real.exp_nonneg _)

theorem memLp_freeAverage {p : Problem} (hp : Regular p) {f : State p → ℂ}
    (hf : Test p f) (t : ℝ) :
    MemLp (freeAverage p t f) 2 (Operators.torusLaw p.N p.M) := by
  letI : Fact (0 < p.M.val) := ⟨p.M.property⟩
  letI := finite_torusLaw p
  let fc : C(State p, ℂ) := ⟨f, continuous_test hf⟩
  apply MemLp.of_bound
    (measurable_freeAverage hp.1.2.2.2.1 (continuous_test hf).measurable t).aestronglyMeasurable
    (Real.exp (|t| * p.bound) * ‖fc‖)
  exact Filter.Eventually.of_forall fun X =>
    norm_freeAverage_le hp.1 (ContinuousMap.norm_coe_le_norm fc) t X

end SFLean.Full.W.MGX047
