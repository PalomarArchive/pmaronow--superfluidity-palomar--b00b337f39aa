module

public import SFLean.W.MGX047.Bounds
public import SFLean.W.MGX047.Moments

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX047
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem norm_quadraticPolynomial_le (φ u : ℝ) :
    ‖(1 : ℂ) - Complex.I * (φ : ℂ) - (φ : ℂ)^2/2 - (u : ℂ)‖ ≤
      2 + 2*φ^2 + |u| := by
  have hφ : |φ| ≤ 1 + φ^2 := by
    nlinarith [sq_nonneg (|φ|-1), sq_abs φ]
  calc
    _ ≤ ‖(1 : ℂ) - Complex.I * (φ : ℂ) - (φ : ℂ)^2/2‖ + ‖(u : ℂ)‖ := norm_sub_le _ _
    _ ≤ (‖(1 : ℂ) - Complex.I * (φ : ℂ)‖ + ‖(φ : ℂ)^2/2‖) + ‖(u : ℂ)‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ ((‖(1 : ℂ)‖ + ‖Complex.I * (φ : ℂ)‖) + ‖(φ : ℂ)^2/2‖) + ‖(u : ℂ)‖ := by
      gcongr
      exact norm_sub_le _ _
    _ = 1 + |φ| + φ^2/2 + |u| := by simp [norm_mul, norm_pow, norm_div, Complex.norm_real, sq_abs]
    _ ≤ _ := by nlinarith [sq_nonneg φ]

theorem measurable_quadraticIntegrand {p : Problem} {f : State p → ℂ}
    (hp : Measurable p.potential) (hf : Measurable f) (t : ℝ) :
    Measurable (fun z : State p × (Paths.Direction p.N → C(Paths.Time, ℝ)) =>
      (1 - Complex.I * (freePhase p t z.1 z.2 : ℂ) -
        (freePhase p t z.1 z.2 : ℂ)^2/2 - (t*p.potential z.1 : ℝ)) *
      f (Paths.projectConfiguration p.N p.M (liftedFreePath p t z.1 z.2 Paths.oneTime))) := by
  have hφ := (measurable_freePhase p t).complex_ofReal
  have hV : Measurable (fun z : State p × (Paths.Direction p.N → C(Paths.Time, ℝ)) =>
      ((t * p.potential z.1 : ℝ) : ℂ)) :=
    ((hp.comp measurable_fst).const_mul t).complex_ofReal
  exact ((((measurable_const (a := (1 : ℂ))).sub (hφ.const_mul Complex.I)).sub
    ((hφ.pow_const 2).div_const 2)).sub hV).mul (hf.comp (measurable_endpoint p t))

theorem norm_quadraticAverage_le (h7 : N7FreeMomentStatement) {p : Problem}
    (hp : Valid p) {f : State p → ℂ} (hf : Measurable f) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ X, ‖f X‖ ≤ B) (t : ℝ) (ht : 0 < t) (X : State p) :
    ‖quadraticAverage p t f X‖ ≤
      (2 + 2*phaseMomentBound p t + |t| * p.bound) * B := by
  letI := probability_coordinateWiener p.N
  have hpb : 0 ≤ p.bound := hp.2.2.2.2.1
  have hi := integrable_freePhase_sq h7 p t X ht
  have hbound : Integrable (fun w => (2 + 2*(freePhase p t X w)^2 + |t| * p.bound)*B)
      (coordinateWiener p.N) :=
    (((integrable_const (2 : ℝ)).add (hi.const_mul 2)).add
      (integrable_const (|t| * p.bound))).mul_const B
  have hpoint (w : Paths.Direction p.N → C(Paths.Time, ℝ)) :
      ‖(1 - Complex.I * (freePhase p t X w : ℂ) -
        (freePhase p t X w : ℂ)^2/2 - (t*p.potential X : ℝ)) *
        f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))‖ ≤
      (2 + 2*(freePhase p t X w)^2 + |t| * p.bound)*B := by
    rw [norm_mul]
    apply mul_le_mul _ (hb _) (norm_nonneg _) _
    · exact (norm_quadraticPolynomial_le _ _).trans (by
        rw [abs_mul]
        gcongr
        exact hp.2.2.2.2.2.1 X)
    · positivity
  calc
    _ ≤ ∫ w, (2 + 2*(freePhase p t X w)^2 + |t| * p.bound)*B ∂coordinateWiener p.N :=
      norm_integral_le_of_norm_le hbound (Filter.Eventually.of_forall hpoint)
    _ = (2 + 2*(∫ w, (freePhase p t X w)^2 ∂coordinateWiener p.N) +
        |t| * p.bound)*B := by
      rw [integral_mul_const]
      congr 1
      have hfirst : Integrable (fun w => 2 + 2*(freePhase p t X w)^2)
          (coordinateWiener p.N) := (integrable_const (2 : ℝ)).add (hi.const_mul 2)
      have h := integral_add hfirst (integrable_const (|t| * p.bound))
      change (∫ w, 2 + 2*(freePhase p t X w)^2 + |t| * p.bound ∂coordinateWiener p.N) = _ at h
      rw [h]
      have h' := integral_add (integrable_const (2 : ℝ) (μ := coordinateWiener p.N)) (hi.const_mul 2)
      change (∫ w, 2 + 2*(freePhase p t X w)^2 ∂coordinateWiener p.N) = _ at h'
      rw [h', integral_const_mul]
      simp
    _ ≤ _ := by
      gcongr
      exact integral_freePhase_sq_le_uniform h7 p t ht X

theorem memLp_quadraticAverage (h7 : N7FreeMomentStatement) {p : Problem}
    (hp : Regular p) {f : State p → ℂ} (hf : Test p f) (t : ℝ) (ht : 0 < t) :
    MemLp (quadraticAverage p t f) 2 (Operators.torusLaw p.N p.M) := by
  letI : Fact (0 < p.M.val) := ⟨p.M.property⟩
  letI := finite_torusLaw p
  let fc : C(State p, ℂ) := ⟨f, continuous_test hf⟩
  apply MemLp.of_bound
    (measurable_quadraticAverage hp.1.2.2.2.1 (continuous_test hf).measurable t).aestronglyMeasurable
    ((2 + 2*phaseMomentBound p t + |t| * p.bound) * ‖fc‖)
  exact Filter.Eventually.of_forall fun X => norm_quadraticAverage_le h7 hp.1
    (continuous_test hf).measurable (norm_nonneg fc) (ContinuousMap.norm_coe_le_norm fc) t ht X

theorem averages_memLp (h7 : N7FreeMomentStatement) (p : Problem) (hp : Regular p)
    (f : State p → ℂ) (hf : Test p f) (t : ℝ) (ht : 0 < t) :
    MemLp (freeAverage p t f) 2 (Operators.torusLaw p.N p.M) ∧
      MemLp (quadraticAverage p t f) 2 (Operators.torusLaw p.N p.M) :=
  ⟨memLp_freeAverage hp hf t, memLp_quadraticAverage h7 hp hf t ht⟩

end SFLean.Full.W.MGX047
