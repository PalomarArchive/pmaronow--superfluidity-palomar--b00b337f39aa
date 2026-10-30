module

public import SFLean.W.MGX047.Integrands

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX047
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem norm_scaledFullRemainder_le_sq (φ P v B : ℝ) (hB : 0 ≤ B)
    (hP : |P| ≤ B) (hv : |v| ≤ B) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (htB : t*B ≤ 1) :
    ‖t⁻¹ • fullRemainder φ (t*v) (t*P)‖ ≤ (4*t⁻¹+B)*φ^2+B^2+3*B := by
  have hφ : |φ| ≤ 1+φ^2 := by nlinarith [sq_nonneg (|φ|-1), sq_abs φ]
  have hPv : |P-v| ≤ 2*B := (abs_sub P v).trans (by linarith)
  have hnorm : ‖t⁻¹ • phaseRemainder φ‖ ≤ t⁻¹*(4*φ^2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    exact mul_le_mul_of_nonneg_left (norm_phaseRemainder_le φ) (inv_nonneg.mpr ht.le)
  have hid : t⁻¹ • fullRemainder φ (t*v) (t*P) = t⁻¹ • phaseRemainder φ +
      t⁻¹ • (fullRemainder φ (t*v) (t*P)-phaseRemainder φ) := by
    rw [← smul_add]
    congr 1
    abel
  rw [hid]
  apply (norm_add_le _ _).trans
  apply (add_le_add hnorm (norm_scaledRemainder_sub_phase_le B P v φ hB hv ht htB)).trans
  have h1 := mul_le_mul_of_nonneg_left hφ hB
  have h2 := mul_le_mul_of_nonneg_right ht1 (sq_nonneg B)
  nlinarith

theorem norm_scaledFullRemainder_le_bound (φ P v B D : ℝ) (hB : 0 ≤ B)
    (hP : |P| ≤ B) (hv : |v| ≤ B) (hD : 0 ≤ D) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (htB : t*B ≤ 1) (hφ : φ^2 ≤ D*t) :
    ‖t⁻¹ • fullRemainder φ (t*v) (t*P)‖ ≤ (4+B)*D+B^2+3*B := by
  apply (norm_scaledFullRemainder_le_sq φ P v B hB hP hv ht ht1 htB).trans
  have hφ' : φ^2 ≤ D := hφ.trans (mul_le_of_le_one_right hD ht1)
  have hdiv : t⁻¹*φ^2 ≤ D := by
    apply (mul_le_mul_of_nonneg_left hφ (inv_nonneg.mpr ht.le)).trans_eq
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hφ' hB]

def remainderAverage (p : Problem) (t : ℝ) (f : State p → ℂ) (X : State p) : ℂ :=
  ∫ w, remainderIntegrand p t f X w ∂coordinateWiener p.N

theorem measurable_remainderAverage {p : Problem} {f : State p → ℂ}
    (hp : Measurable p.potential) (hf : Measurable f) (t : ℝ) :
    Measurable (remainderAverage p t f) := by
  letI := probability_coordinateWiener p.N
  exact (measurable_remainderIntegrand hp hf t).stronglyMeasurable.integral_prod_right'.measurable

theorem tendsto_remainderAverage (h3 : N3ConvergenceStatement) (h7 : N7FreeMomentStatement)
    {p : Problem} (hp : Regular p) {f : State p → ℂ} (hf : Test p f) (X : State p) :
    Tendsto (fun t : ℝ => remainderAverage p t f X) (𝓝[>] 0) (𝓝 0) := by
  letI : Fact (0 < p.M.val) := ⟨p.M.property⟩
  letI := probability_coordinateWiener p.N
  let fc : C(State p, ℂ) := ⟨f, continuous_test hf⟩
  let D := fun w => 8*(centralPhase p w)^2 +
    4*(freePhase p (1/2) X w-centralPhase p w)^2
  have hD : Integrable D (coordinateWiener p.N) :=
    ((memLp_centralPhase h7 p).integrable_sq.const_mul 8).add
      (((memLp_freePhase h7 p (1/2) X (by norm_num)).sub
        (memLp_centralPhase h7 p)).integrable_sq.const_mul 4)
  have hb : 0 ≤ p.bound := hp.1.2.2.2.2.1
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 ∧ t*p.bound ≤ 1 := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      (ht.mul_const p.bound).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)*p.bound < 1))]
      with t ht ht1 htB
    exact ⟨ht, ht1.le, htB.le⟩
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := coordinateWiener p.N) (l := 𝓝[>] (0 : ℝ)) (f := fun _ => (0 : ℂ))
    (fun w => ((4+p.bound)*D w+p.bound^2+3*p.bound)*‖fc‖)
    (Filter.Eventually.of_forall fun t => ((measurable_remainderIntegrand hp.1.2.2.2.1
      (continuous_test hf).measurable t).comp
        ((measurable_const (a := X)).prodMk measurable_id)).aestronglyMeasurable) ?_
    ((((hD.const_mul (4+p.bound)).add (integrable_const (p.bound^2))).add
      (integrable_const (3*p.bound))).mul_const ‖fc‖)
    (remainderIntegrand_tendsto h3 hp (norm_nonneg fc) (ContinuousMap.norm_coe_le_norm fc) X)
  · simpa only [remainderAverage, integral_zero, Function.comp_def, id_eq] using h
  · filter_upwards [hsmall] with t ht
    filter_upwards [freePhase_scaling h3 p] with w hw
    have hsq : (freePhase p t X w)^2 ≤ D w*t := by
      rw [hw t ht.1 X]
      exact scaledPhase_sq_le _ _ ht.1 ht.2.1
    have hc := norm_scaledFullRemainder_le_bound (freePhase p t X w) (p.potential X)
      (meanPotential p t X w) p.bound (D w) hb (hp.1.2.2.2.2.2.1 X)
      (abs_meanPotential_le hp.1 t X w) (by dsimp [D]; positivity)
      ht.1 ht.2.1 ht.2.2 hsq
    calc
      ‖remainderIntegrand p t f X w‖ =
          ‖t⁻¹ • fullRemainder (freePhase p t X w) (freePotential p t X w) (t*p.potential X)‖ *
            ‖f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))‖ := by
        simp only [remainderIntegrand, norm_smul, norm_mul, mul_assoc]
      _ ≤ ((4+p.bound)*D w+p.bound^2+3*p.bound)*‖fc‖ :=
        mul_le_mul hc (ContinuousMap.norm_coe_le_norm fc _) (norm_nonneg _) (by dsimp [D]; positivity)

def phaseMomentConstant (p : Problem) : ℝ :=
  ‖p.field‖^2 * (p.N : ℝ)^2 * (3 + (3*p.M.val+‖p.center‖)^2)

theorem phaseMomentConstant_nonneg (p : Problem) : 0 ≤ phaseMomentConstant p := by
  unfold phaseMomentConstant
  positivity

theorem phaseMomentBound_le (p : Problem) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    phaseMomentBound p t ≤ t*phaseMomentConstant p := by
  unfold phaseMomentBound phaseMomentConstant
  calc
    _ = ‖p.field‖^2 * (p.N : ℝ)^2 * t * (3*t + (3*p.M.val+‖p.center‖)^2) := by ring
    _ ≤ ‖p.field‖^2 * (p.N : ℝ)^2 * t * (3 + (3*p.M.val+‖p.center‖)^2) := by
      gcongr
      linarith
    _ = _ := by ring

theorem norm_remainderAverage_le (h7 : N7FreeMomentStatement) {p : Problem}
    (hp : Regular p) {f : State p → ℂ} (hf : Test p f) {F : ℝ}
    (hF : 0 ≤ F) (hfb : ∀ X, ‖f X‖ ≤ F) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (htB : t*p.bound ≤ 1) (X : State p) :
    ‖remainderAverage p t f X‖ ≤
      ((4+p.bound)*phaseMomentConstant p+p.bound^2+3*p.bound)*F := by
  letI := probability_coordinateWiener p.N
  have hb : 0 ≤ p.bound := hp.1.2.2.2.2.1
  have hi := integrable_freePhase_sq h7 p t X ht
  let S := ∫ w, (freePhase p t X w)^2 ∂coordinateWiener p.N
  have hS : S ≤ t*phaseMomentConstant p :=
    (integral_freePhase_sq_le_uniform h7 p t ht X).trans (phaseMomentBound_le p ht ht1)
  have hS1 : S ≤ phaseMomentConstant p := hS.trans
    (mul_le_of_le_one_left (phaseMomentConstant_nonneg p) ht1)
  have hdiv : t⁻¹*S ≤ phaseMomentConstant p := by
    apply (mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr ht.le)).trans_eq
    field_simp
  have hint : Integrable (fun w => ((4*t⁻¹+p.bound)*(freePhase p t X w)^2+
      p.bound^2+3*p.bound)*F) (coordinateWiener p.N) :=
    ((((hi.const_mul (4*t⁻¹+p.bound)).add (integrable_const (p.bound^2))).add
      (integrable_const (3*p.bound))).mul_const F)
  have hpoint (w : Paths.Direction p.N → C(Paths.Time, ℝ)) :
      ‖remainderIntegrand p t f X w‖ ≤
        ((4*t⁻¹+p.bound)*(freePhase p t X w)^2+p.bound^2+3*p.bound)*F := by
    have hc := norm_scaledFullRemainder_le_sq (freePhase p t X w) (p.potential X)
      (meanPotential p t X w) p.bound hb (hp.1.2.2.2.2.2.1 X)
      (abs_meanPotential_le hp.1 t X w) ht ht1 htB
    calc
      ‖remainderIntegrand p t f X w‖ =
          ‖t⁻¹ • fullRemainder (freePhase p t X w) (freePotential p t X w) (t*p.potential X)‖ *
            ‖f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))‖ := by
        simp only [remainderIntegrand, norm_smul, norm_mul, mul_assoc]
      _ ≤ _ := mul_le_mul hc (hfb _) (norm_nonneg _) (by positivity)
  calc
    _ ≤ ∫ w, ((4*t⁻¹+p.bound)*(freePhase p t X w)^2+p.bound^2+3*p.bound)*F
        ∂coordinateWiener p.N := norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hpoint)
    _ = ((4*t⁻¹+p.bound)*S+p.bound^2+3*p.bound)*F := by
      rw [integral_mul_const]
      congr 1
      have hadd := integral_add
        ((hi.const_mul (4*t⁻¹+p.bound)).add (integrable_const (p.bound^2)))
        (integrable_const (3*p.bound))
      simp only [Pi.add_apply] at hadd
      rw [hadd]
      have hadd' := integral_add (hi.const_mul (4*t⁻¹+p.bound)) (integrable_const (p.bound^2))
      rw [hadd', integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      rfl
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hF
      nlinarith [mul_le_mul_of_nonneg_left hS1 hb]

end SFLean.Full.W.MGX047
