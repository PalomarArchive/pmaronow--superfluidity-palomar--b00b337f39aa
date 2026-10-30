module

public import SFLean.Full.Normal.WeakNodes
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX039
open SFLean.Full.Operators SFLean.Full.Normal

theorem circleLaw_eq (L : Length) :
    circleLaw L = (MeasureTheory.volume : Measure (AddCircle L.val)) := by
  unfold circleLaw
  rw [show realLebesgue = (MeasureTheory.volume : Measure ℝ) from rfl,
    restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq (n : ℕ) (L : Length) :
    torusLaw n L = (MeasureTheory.volume : Measure (Configuration n L)) := by
  simp only [torusLaw, circleLaw_eq]
  rfl

theorem singleLaw_finite (L : Length) : IsFiniteMeasure (singleLaw L) := by
  simp only [singleLaw, circleLaw_eq]
  infer_instance

theorem torusLaw_finite (n : ℕ) (L : Length) : IsFiniteMeasure (torusLaw n L) := by
  rw [torusLaw_eq]
  infer_instance

theorem torusLaw_haar (n : ℕ) (L : Length) : (torusLaw n L).IsAddHaarMeasure := by
  rw [torusLaw_eq]
  exact Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite

theorem project_lipschitz (n : ℕ) (L : Length) : LipschitzWith 1 (project n L) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro c
  have h : LipschitzWith 1 (fun x : ℝ => (x : AddCircle L.val)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    exact QuotientAddGroup.norm_mk_le_norm
  exact (h.dist_le_mul (X i c) (Y i c)).trans (by
    simpa only [NNReal.coe_one, one_mul] using
      (dist_le_pi_dist (X i) (Y i) c).trans (dist_le_pi_dist X Y i))

theorem representative_measurable (n : ℕ) (L : Length) :
    Measurable (representative n L) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro c
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco L.val 0).measurable.comp
      ((measurable_pi_apply c).comp (measurable_pi_apply i)))

def liftLaw (n : ℕ) : Measure (Lift n) :=
  Measure.pi (fun _ => Measure.pi (fun _ : Fin 3 => realLebesgue))

def liftCube (n : ℕ) (L : Length) : Set (Lift n) :=
  univ.pi (fun _ => univ.pi (fun _ => Ico 0 L.val))

theorem project_preserving (n : ℕ) (L : Length) :
    MeasurePreserving (project n L) ((liftLaw n).restrict (liftCube n L))
      (torusLaw n L) := by
  letI : SigmaFinite realLebesgue := by
    change SigmaFinite (MeasureTheory.volume : Measure ℝ)
    infer_instance
  letI : IsFiniteMeasure (circleLaw L) := by rw [circleLaw_eq]; infer_instance
  letI := singleLaw_finite L
  have h : MeasurePreserving (fun x : ℝ => (x : AddCircle L.val))
      (realLebesgue.restrict (Ico 0 L.val)) (circleLaw L) :=
    ⟨AddCircle.measurable_mk', rfl⟩
  have ht := measurePreserving_pi
    (fun _ : Fin 3 => realLebesgue.restrict (Ico 0 L.val))
    (fun _ : Fin 3 => circleLaw L) (fun _ => h)
  have hp := measurePreserving_pi
    (fun _ : Fin n => Measure.pi (fun _ : Fin 3 => realLebesgue.restrict (Ico 0 L.val)))
    (fun _ : Fin n => singleLaw L) (fun _ => ht)
  simpa only [SFLean.Full.Operators.project, liftLaw, liftCube, torusLaw, singleLaw,
    Measure.restrict_pi_pi] using! hp

theorem lift_differentiable_iff (n : ℕ) (L : Length)
    (f : Configuration n L → ℂ) (X Y : Lift n)
    (h : project n L X = project n L Y) :
    DifferentiableAt ℝ (fun Z => f (project n L Z)) X ↔
      DifferentiableAt ℝ (fun Z => f (project n L Z)) Y := by
  have he : (fun Z => f (project n L (Z + (X - Y)))) =
      (fun Z => f (project n L Z)) := by
    funext Z
    change f (OAI.HardSphere.project n L (Z + (X - Y))) = _
    rw [OAI.HardSphere.project_add, OAI.HardSphere.project_sub]
    change f (project n L Z + (project n L X - project n L Y)) = _
    rw [h, sub_self, add_zero]
  have ht := differentiableAt_comp_add_right
    (𝕜 := ℝ) (f := fun Z => f (project n L Z)) (x := Y) (X - Y)
  simpa only [he, show Y + (X - Y) = X by abel] using ht.symm

theorem ae_lift_differentiable_of_lift {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} {K : ℝ≥0}
    (hl : LipschitzWith K (fun Z => f (project n L Z))) :
    ∀ᵐ X ∂torusLaw n L,
      DifferentiableAt ℝ (fun Z => f (project n L Z)) (representative n L X) := by
  have hm : (liftLaw n).IsAddHaarMeasure := by
    change (MeasureTheory.volume : Measure (Fin n → Fin 3 → ℝ)).IsAddHaarMeasure
    exact Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite
  letI := hm
  have hd := hl.ae_differentiableAt (μ := liftLaw n)
  rw [← (project_preserving n L).map_eq]
  apply (ae_map_iff (project_preserving n L).aemeasurable
    ((measurableSet_of_differentiableAt ℝ _).preimage (representative_measurable n L))).2
  filter_upwards [ae_restrict_of_ae hd] with X hX
  apply (lift_differentiable_iff n L f X _ ?_).1 hX
  exact (OAI.HardSphere.project_representative n L _).symm

theorem ae_lift_differentiable {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∀ᵐ X ∂torusLaw n L,
      DifferentiableAt ℝ (fun Z => f (project n L Z)) (representative n L X) :=
  ae_lift_differentiable_of_lift (by
    simpa only [mul_one, Function.comp_def] using hf.comp (project_lipschitz n L))

theorem torusDerivative_measurable (n : ℕ) (L : Length)
    (f : Configuration n L → ℂ) (p : Direction n) :
    Measurable (torusDerivative n L f p) :=
  (measurable_fderiv_apply_const ℝ (fun Z => f (project n L Z))
    (Pi.single p.1 (Pi.single p.2 1))).comp (representative_measurable n L)

theorem torusDerivative_bound {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} {K : ℝ≥0}
    (hl : LipschitzWith K (fun Z => f (project n L Z)))
    (p : Direction n) (X : Configuration n L) : ‖torusDerivative n L f p X‖ ≤ K := by
  unfold torusDerivative
  calc
    _ ≤ ‖fderiv ℝ (fun Z => f (project n L Z)) (representative n L X)‖ *
        ‖Pi.single p.1 (Pi.single p.2 (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ K := by
      simpa only [Pi.norm_single, norm_one, mul_one] using
        norm_fderiv_le_of_lipschitz ℝ hl (x₀ := representative n L X)

theorem torusDerivative_memLp {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} {K : ℝ≥0}
    (hf : LipschitzWith K (fun Z => f (project n L Z)))
    (p : Direction n) : MemLp (torusDerivative n L f p) 2 (torusLaw n L) := by
  letI := torusLaw_finite n L
  exact (memLp_top_of_bound (torusDerivative_measurable n L f p).aestronglyMeasurable
    K (Eventually.of_forall (torusDerivative_bound hf p))).mono_exponent (by norm_num)

def translate {n : ℕ} {L : Length} (p : Direction n) (t : ℝ)
    (X : Configuration n L) : Configuration n L :=
  OAI.HardSphere.coordinateLine X p (t : AddCircle L.val)

theorem hasDerivAt_translate {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} {X : Configuration n L}
    (hf : DifferentiableAt ℝ (fun Z => f (project n L Z)) (representative n L X))
    (p : Direction n) :
    HasDerivAt (fun t => f (translate p t X)) (torusDerivative n L f p X) 0 := by
  let e : Lift n := Pi.single p.1 (Pi.single p.2 1)
  have he : HasDerivAt (fun t : ℝ => representative n L X + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (representative n L X)
  have hf' : HasFDerivAt (fun Z => f (project n L Z))
      (fderiv ℝ (fun Z => f (project n L Z)) (representative n L X))
      (representative n L X + (0 : ℝ) • e) := by simpa using hf.hasFDerivAt
  have h := hf'.comp_hasDerivAt 0 he
  convert h using 1
  · funext t
    exact congrArg f (OAI.HardSphere.project_coordinateLine X p t).symm
  · rfl

theorem translate_dist {n : ℕ} {L : Length}
    (p : Direction n) (t : ℝ) (X : Configuration n L) :
    dist (translate p t X) X ≤ |t| := by
  simp only [translate, OAI.HardSphere.coordinateLine, dist_eq_norm,
    add_sub_cancel_left, Pi.norm_single]
  exact QuotientAddGroup.norm_mk_le_norm

theorem translate_preserving {n : ℕ} {L : Length} (p : Direction n) (t : ℝ) :
    MeasurePreserving (translate (L := L) p t) (torusLaw n L) (torusLaw n L) := by
  letI := torusLaw_haar n L
  exact measurePreserving_add_right (torusLaw n L) _

theorem translate_norm_sub {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} {K : ℝ≥0}
    (hf : LipschitzWith K (fun Z => f (project n L Z)))
    (p : Direction n) (t : ℝ) (X : Configuration n L) :
    ‖f (translate p t X) - f X‖ ≤ (K : ℝ) * |t| := by
  have h := hf.norm_sub_le
    (representative n L X + t • (Pi.single p.1 (Pi.single p.2 1) : Lift n))
    (representative n L X)
  change ‖f (OAI.HardSphere.project n L (OAI.HardSphere.representative n L X +
    t • (Pi.single p.1 (Pi.single p.2 1) : Lift n))) -
    f (OAI.HardSphere.project n L (OAI.HardSphere.representative n L X))‖ ≤ _ at h
  simpa only [translate, OAI.HardSphere.project_coordinateLine,
    OAI.HardSphere.project_representative, add_sub_cancel_left,
    norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] using! h

theorem integral_differenceQuotient {n : ℕ} {L : Length}
    {f ψ : Configuration n L → ℂ} {K : ℝ≥0}
    (hf : LipschitzWith K (fun Z => f (project n L Z)))
    (hψ : Integrable ψ (torusLaw n L)) (p : Direction n) :
    Tendsto (fun t : ℝ => ∫ X, (t⁻¹ • (f (translate p t X) - f X)) * ψ X ∂torusLaw n L)
      (𝓝[>] 0) (𝓝 (∫ X, torusDerivative n L f p X * ψ X ∂torusLaw n L)) := by
  have hc : Continuous f := OAI.HardSphere.continuous_of_continuous_lift hf.continuous
  apply tendsto_integral_filter_of_dominated_convergence (fun X => (K : ℝ) * ‖ψ X‖)
  · filter_upwards with t
    exact ((hc.comp (continuous_id.add continuous_const)).sub
      hc).aestronglyMeasurable.const_smul t⁻¹ |>.mul hψ.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    filter_upwards with X
    calc
      ‖(t⁻¹ • (f (translate p t X) - f X)) * ψ X‖ =
          (t⁻¹ * ‖f (translate p t X) - f X‖) * ‖ψ X‖ := by
        simp [norm_mul, norm_smul, abs_of_pos ht]
      _ ≤ (t⁻¹ * ((K : ℝ) * |t|)) * ‖ψ X‖ := by
        gcongr
        exact translate_norm_sub hf p t X
      _ = (K : ℝ) * ‖ψ X‖ := by rw [abs_of_pos ht]; field_simp
  · exact hψ.norm.const_mul _
  · filter_upwards [ae_lift_differentiable_of_lift hf] with X hX
    have h := (hasDerivAt_translate hX p).tendsto_slope_zero_right
    simpa only [translate, OAI.HardSphere.coordinateLine, AddCircle.coe_zero,
      Pi.single_zero, add_zero, zero_add] using h.mul tendsto_const_nhds

theorem smooth_lift_lipschitz {n : ℕ} {L : Length} {f : Configuration n L → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Z => f (project n L Z))) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Z => f (project n L Z)) := by
  let D := fun X : Configuration n L => fderiv ℝ
    (fun Z : Lift n => f (OAI.HardSphere.project n L Z)) (OAI.HardSphere.representative n L X)
  have he (Y : Lift n) : D (OAI.HardSphere.project n L Y) =
      fderiv ℝ (fun Z => f (OAI.HardSphere.project n L Z)) Y :=
    OAI.HardSphere.fderiv_lift_eq f (OAI.HardSphere.project_representative n L _)
  have hc : Continuous D := by
    apply OAI.HardSphere.continuous_of_continuous_lift
    simp only [he]
    exact hf.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨Real.toNNReal M, lipschitzWith_of_nnnorm_fderiv_le
    (hf.differentiable (by simp)) ?_⟩
  intro Y
  apply NNReal.coe_le_coe.mp
  calc
    ‖fderiv ℝ (fun Z => f (project n L Z)) Y‖ = ‖D (OAI.HardSphere.project n L Y)‖ := by
      rw [he]
      rfl
    _ ≤ M := hM _ (mem_univ _)
    _ ≤ Real.toNNReal M := Real.le_coe_toNNReal M

theorem mul_lift_lipschitz {n : ℕ} {L : Length} {f g : Configuration n L → ℂ}
    {K C : ℝ≥0} (hf : LipschitzWith K (fun Z => f (project n L Z)))
    (hg : LipschitzWith C (fun Z => g (project n L Z))) :
    ∃ B : ℝ≥0, LipschitzWith B (fun Z => f (project n L Z) * g (project n L Z)) := by
  have hfc : Continuous f := OAI.HardSphere.continuous_of_continuous_lift hf.continuous
  have hgc : Continuous g := OAI.HardSphere.continuous_of_continuous_lift hg.continuous
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hfc.continuousOn
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hgc.continuousOn
  have hA' X : ‖f X‖ ≤ (Real.toNNReal A : ℝ) := (hA X (mem_univ _)).trans (Real.le_coe_toNNReal A)
  have hB' X : ‖g X‖ ≤ (Real.toNNReal B : ℝ) := (hB X (mem_univ _)).trans (Real.le_coe_toNNReal B)
  refine ⟨Real.toNNReal A * C + Real.toNNReal B * K, LipschitzWith.of_dist_le_mul ?_⟩
  intro X Y
  rw [dist_eq_norm]
  calc
    _ = ‖f (project n L X) * (g (project n L X) - g (project n L Y)) +
        (f (project n L X) - f (project n L Y)) * g (project n L Y)‖ := by congr 1; ring
    _ ≤ ‖f (project n L X)‖ * ‖g (project n L X) - g (project n L Y)‖ +
        ‖f (project n L X) - f (project n L Y)‖ * ‖g (project n L Y)‖ := by
      simpa only [norm_mul] using norm_add_le
        (f (project n L X) * (g (project n L X) - g (project n L Y)))
        ((f (project n L X) - f (project n L Y)) * g (project n L Y))
    _ ≤ (Real.toNNReal A : ℝ) * ((C : ℝ) * dist X Y) +
        ((K : ℝ) * dist X Y) * (Real.toNNReal B : ℝ) := by
      gcongr
      · exact hA' _
      · simpa only [dist_eq_norm] using hg.norm_sub_le X Y
      · simpa only [dist_eq_norm] using hf.norm_sub_le X Y
      · exact hB' _
    _ = _ := by push_cast; ring

theorem integral_torusDerivative_eq_zero {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} {K : ℝ≥0}
    (hf : LipschitzWith K (fun Z => f (project n L Z))) (p : Direction n) :
    (∫ X, torusDerivative n L f p X ∂torusLaw n L) = 0 := by
  letI := torusLaw_finite n L
  letI := torusLaw_haar n L
  have hc : Continuous f := OAI.HardSphere.continuous_of_continuous_lift hf.continuous
  have hi : Integrable f (torusLaw n L) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (t : ℝ) : (∫ X, (t⁻¹ • (f (translate p t X) - f X)) * (1 : ℂ) ∂torusLaw n L) = 0 := by
    simp only [mul_one, integral_smul]
    have hit : Integrable (fun X => f (translate p t X)) (torusLaw n L) := by
      simpa only [Function.comp_def] using
        ((translate_preserving p t).integrable_comp hi.aestronglyMeasurable).2 hi
    rw [integral_sub hit hi]
    change t⁻¹ • ((∫ X, f (X + _) ∂torusLaw n L) - ∫ X, f X ∂torusLaw n L) = 0
    rw [integral_add_right_eq_self, sub_self, smul_zero]
  have h := integral_differenceQuotient hf (integrable_const (1 : ℂ)) p
  simp only [mul_one] at he h
  simp_rw [he] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end SFLean.Full.W.NIX039
