module

public import SFLean.W.NIX038.Regularity
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-! Periodic coordinate slices and integration by parts for real Lipschitz functions. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.NIX038
open SFLean.Full.Operators SFLean.Full.Normal

def line {n : ℕ} {L : Length} (Z : Configuration n L) (p : Direction n)
    (t : AddCircle L.val) : Configuration n L :=
  Z + Pi.single p.1 (Pi.single p.2 t)

theorem line_add {n : ℕ} {L : Length} (Z : Configuration n L) (p : Direction n)
    (s t : AddCircle L.val) : line (line Z p s) p t = line Z p (s + t) := by
  simp only [line, Pi.single_add]
  abel

theorem continuous_line {n : ℕ} {L : Length} (p : Direction n) :
    Continuous (fun z : Configuration n L × AddCircle L.val => line z.1 p z.2) := by
  unfold line
  apply continuous_fst.add
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hi : i = p.1 <;> by_cases hj : j = p.2 <;>
    simp only [Pi.single_apply, hi, hj, ↓reduceIte]
  · exact continuous_snd
  all_goals exact continuous_const

theorem real_line_lipschitz {n : ℕ} {L : Length} (Z : Configuration n L)
    (p : Direction n) : LipschitzWith 1 (fun t : ℝ => line Z p (t : AddCircle L.val)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [NNReal.coe_one, one_mul, line, dist_add_left]
  rw [dist_eq_norm, ← Pi.single_sub, ← Pi.single_sub, Pi.norm_single, Pi.norm_single]
  simpa only [dist_eq_norm, ← AddCircle.coe_sub] using
    (QuotientAddGroup.norm_mk_le_norm (m := s - t) (S := AddSubgroup.zmultiples L.val))

/-- The coordinate derivative is used through absolute continuity on periodic slices. -/
def realLineDerivative {n : ℕ} {L : Length} (f : Configuration n L → ℝ)
    (p : Direction n) (Z : Configuration n L) : ℝ :=
  deriv (fun t : ℝ => f (line Z p (t : AddCircle L.val))) 0

theorem lineDerivative_at {n : ℕ} {L : Length} (f : Configuration n L → ℝ)
    (p : Direction n) (Z : Configuration n L) (t : ℝ) :
    realLineDerivative f p (line Z p (t : AddCircle L.val)) =
      deriv (fun s : ℝ => f (line Z p (s : AddCircle L.val))) t := by
  unfold realLineDerivative
  simp only [line_add, ← AddCircle.coe_add]
  simpa only [add_zero] using
    deriv_comp_const_add (fun s : ℝ => f (line Z p (s : AddCircle L.val))) t 0

theorem measurable_realLineDerivative {n : ℕ} {L : Length}
    {f : Configuration n L → ℝ} (hf : Continuous f) (p : Direction n) :
    Measurable (realLineDerivative f p) := by
  have hc : Continuous (fun z : Configuration n L × ℝ =>
      f (line z.1 p (z.2 : AddCircle L.val))) :=
    hf.comp ((continuous_line p).comp
      (continuous_fst.prodMk ((AddCircle.continuous_mk' L.val).comp continuous_snd)))
  exact (measurable_deriv_with_param
    (f := fun (Z : Configuration n L) (t : ℝ) => f (line Z p (t : AddCircle L.val))) hc).comp
    (measurable_id.prodMk measurable_const)

theorem realLineDerivative_bound {n : ℕ} {L : Length} {K : ℝ≥0}
    {f : Configuration n L → ℝ} (hf : LipschitzWith K f) (p : Direction n)
    (Z : Configuration n L) : ‖realLineDerivative f p Z‖ ≤ K := by
  have h : LipschitzWith K (f ∘ fun t : ℝ => line Z p (t : AddCircle L.val)) := by
    simpa only [mul_one] using hf.comp (real_line_lipschitz Z p)
  exact norm_deriv_le_of_lipschitz h

theorem realLineDerivative_memLp {n : ℕ} {L : Length} {K : ℝ≥0}
    {f : Configuration n L → ℝ} (hf : LipschitzWith K f) (p : Direction n) :
    MemLp (fun Z => (realLineDerivative f p Z : ℂ)) 2 (torusLaw n L) := by
  letI := torusLaw_finite n L
  apply (memLp_top_of_bound
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_realLineDerivative hf.continuous p)).aestronglyMeasurable)
    (K : ℝ) (Filter.Eventually.of_forall fun Z => ?_)).mono_exponent (by norm_num)
  change ‖(realLineDerivative f p Z : ℂ)‖ ≤ K
  simpa only [Complex.norm_real, Real.norm_eq_abs] using realLineDerivative_bound hf p Z

theorem circleLaw_eq (L : Length) :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  change (Measure.map (fun x : ℝ => (x : AddCircle L.val))
    ((MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val))) = _
  rw [restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_rightInvariant (n : ℕ) (L : Length) :
    (torusLaw n L).IsAddRightInvariant := by
  letI := circleLaw_finite L
  letI : (circleLaw L).IsAddLeftInvariant := by rw [circleLaw_eq]; infer_instance
  letI : (Measure.pi (fun _ : Fin 3 => circleLaw L)).IsAddLeftInvariant := by
    exact Measure.pi.isAddLeftInvariant _
  letI : (torusLaw n L).IsAddLeftInvariant := by
    unfold torusLaw
    exact Measure.pi.isAddLeftInvariant _
  exact IsAddLeftInvariant.isAddRightInvariant

theorem circleLaw_real_univ (L : Length) : (circleLaw L).real univ = L.val := by
  rw [circleLaw_eq, Measure.real, AddCircle.measure_univ,
    ENNReal.toReal_ofReal L.property.le]

theorem integral_zero_of_line_integral_zero {n : ℕ} {L : Length}
    {H : Configuration n L → ℝ} (hm : Measurable H)
    (hB : ∃ B : ℝ, ∀ Z, ‖H Z‖ ≤ B) (p : Direction n)
    (hz : ∀ Z, (∫ t, H (line Z p t) ∂circleLaw L) = 0) :
    (∫ Z, H Z ∂torusLaw n L) = 0 := by
  letI : BorelSpace (Configuration n L) := Pi.borelSpace
  letI := circleLaw_finite L
  letI := torusLaw_finite n L
  letI := torusLaw_rightInvariant n L
  obtain ⟨B, hB⟩ := hB
  have hi : Integrable (fun q : AddCircle L.val × Configuration n L => H (line q.2 p q.1))
      ((circleLaw L).prod (torusLaw n L)) :=
    Integrable.of_bound
      ((hm.comp ((continuous_line p).comp continuous_swap).measurable).aestronglyMeasurable)
      B (Filter.Eventually.of_forall fun q => hB _)
  have hs := integral_integral_swap (f := fun t Z => H (line Z p t)) hi
  have ht (t : AddCircle L.val) :
      (∫ Z, H (line Z p t) ∂torusLaw n L) = ∫ Z, H Z ∂torusLaw n L :=
    integral_add_right_eq_self H (Pi.single p.1 (Pi.single p.2 t))
  simp_rw [hz, ht] at hs
  simp only [integral_zero, integral_const, circleLaw_real_univ, smul_eq_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_left L.property.ne'

theorem smooth_test_line {n : ℕ} {L : Length} {τ : Configuration n L → ℂ}
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)))
    (Z : Configuration n L) (p : Direction n) :
    ContDiff ℝ 1 (fun t : ℝ => τ (line Z p (t : AddCircle L.val))) := by
  have hp : ContDiff ℝ 1 (fun t : ℝ => OAI.HardSphere.representative n L Z +
      t • (Pi.single p.1 (Pi.single p.2 1) : Lift n)) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have ht := (hτ.of_le (show (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by simp)).comp hp
  change ContDiff ℝ 1 (fun t : ℝ => τ (OAI.HardSphere.project n L
    (OAI.HardSphere.representative n L Z +
      t • (Pi.single p.1 (Pi.single p.2 1) : Lift n)))) at ht
  change ContDiff ℝ 1 (fun t : ℝ => τ (OAI.HardSphere.coordinateLine Z p (t : AddCircle L.val)))
  simpa only [OAI.HardSphere.project_coordinateLine] using ht

theorem real_circle_integration_by_parts {n : ℕ} {L : Length} {K : ℝ≥0}
    {f : Configuration n L → ℝ} (hf : LipschitzWith K f)
    {τ : Configuration n L → ℂ}
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)))
    (Z : Configuration n L) (p : Direction n) (ℓ : ℂ →L[ℝ] ℝ) :
    (∫ t, f (line Z p t) * ℓ (torusDerivative n L τ p (line Z p t)) ∂circleLaw L) =
      -(∫ t, realLineDerivative f p (line Z p t) * ℓ (τ (line Z p t)) ∂circleLaw L) := by
  let F : ℝ → ℝ := fun t => f (line Z p (t : AddCircle L.val))
  let G : ℝ → ℝ := fun t => ℓ (τ (line Z p (t : AddCircle L.val)))
  have hF : AbsolutelyContinuousOnInterval F 0 L.val :=
    (hf.comp (real_line_lipschitz Z p)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hG : ContDiff ℝ 1 G := ℓ.contDiff.comp (smooth_test_line hτ Z p)
  have hdG (t : ℝ) : deriv G t = ℓ (torusDerivative n L τ p (line Z p (t : AddCircle L.val))) :=
    (ℓ.hasFDerivAt.comp_hasDerivAt t
      (OAI.HardSphere.hasDerivAt_coordinateLine (hτ.differentiable (by simp)) Z p t)).deriv
  have hdF (t : ℝ) : deriv F t = realLineDerivative f p (line Z p (t : AddCircle L.val)) :=
    (lineDerivative_at f p Z t).symm
  have h := hF.integral_mul_deriv_eq_deriv_mul hG.contDiffOn.absolutelyContinuousOnInterval
  simp_rw [hdG, hdF] at h
  simp only [F, G, AddCircle.coe_period, AddCircle.coe_zero, sub_self, zero_sub] at h
  rw [circleLaw_eq, ← AddCircle.intervalIntegral_preimage L.val 0,
    ← AddCircle.intervalIntegral_preimage L.val 0]
  simpa only [zero_add] using h

theorem real_torus_integration_by_parts {n : ℕ} {L : Length} {K : ℝ≥0}
    {f : Configuration n L → ℝ} (hf : LipschitzWith K f)
    {τ : Configuration n L → ℂ}
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)))
    (p : Direction n) (ℓ : ℂ →L[ℝ] ℝ) :
    (∫ Z, f Z * ℓ (torusDerivative n L τ p Z) ∂torusLaw n L) =
      -(∫ Z, realLineDerivative f p Z * ℓ (τ Z) ∂torusLaw n L) := by
  letI : BorelSpace (Configuration n L) := Pi.borelSpace
  letI := circleLaw_finite L
  letI := torusLaw_finite n L
  have ht : Continuous τ := OAI.HardSphere.continuous_of_continuous_lift hτ.continuous
  have hd : Continuous (torusDerivative n L τ p) :=
    OAI.HardSphere.continuous_coordDerivative hτ p
  let A : Configuration n L → ℝ := fun Z => f Z * ℓ (torusDerivative n L τ p Z)
  let B : Configuration n L → ℝ := fun Z => realLineDerivative f p Z * ℓ (τ Z)
  have hA : Continuous A := hf.continuous.mul (ℓ.continuous.comp hd)
  have hB : Measurable B :=
    (measurable_realLineDerivative hf.continuous p).mul (ℓ.continuous.comp ht).measurable
  obtain ⟨a, ha⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn
    (ℓ.continuous.comp ht).continuousOn
  have hbound (Z : Configuration n L) : ‖B Z‖ ≤ (K : ℝ) * b := by
    exact (norm_mul _ _).trans_le (mul_le_mul (realLineDerivative_bound hf p Z)
      (hb Z (mem_univ Z)) (norm_nonneg _) K.coe_nonneg)
  have hiA : Integrable A (torusLaw n L) :=
    hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiB : Integrable B (torusLaw n L) :=
    Integrable.of_bound hB.aestronglyMeasurable ((K : ℝ) * b)
      (Filter.Eventually.of_forall hbound)
  have hz : (∫ Z, A Z + B Z ∂torusLaw n L) = 0 := by
    apply integral_zero_of_line_integral_zero (hA.measurable.add hB)
      ⟨a + (K : ℝ) * b, fun Z => (norm_add_le _ _).trans
        (add_le_add (ha Z (mem_univ Z)) (hbound Z))⟩ p
    intro Z
    have hc : Continuous (line Z p) := OAI.HardSphere.continuous_coordinateLine Z p
    have hiA' : Integrable (fun t => A (line Z p t)) (circleLaw L) :=
      (hA.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiB' : Integrable (fun t => B (line Z p t)) (circleLaw L) :=
      Integrable.of_bound (hB.comp hc.measurable).aestronglyMeasurable ((K : ℝ) * b)
        (Filter.Eventually.of_forall fun t => hbound _)
    change (∫ t, A (line Z p t) + B (line Z p t) ∂circleLaw L) = 0
    rw [integral_add hiA' hiB']
    exact add_eq_zero_iff_eq_neg.mpr (real_circle_integration_by_parts hf hτ Z p ℓ)
  rw [integral_add hiA hiB] at hz
  exact add_eq_zero_iff_eq_neg.mp hz

end SFLean.Full.W.NIX038
