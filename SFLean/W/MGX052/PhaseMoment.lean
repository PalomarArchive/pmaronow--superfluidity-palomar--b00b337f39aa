module

public import SFLean.W.MGX052.RawMoment
public import SFLean.W.MGX052.PathDefect

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX052
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem l2_sq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow]

theorem areaMajorant_integrable (h7 : N7FreeMomentStatement) (p : Problem) (hp : Valid p)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (u : Hilbert p) :
    Integrable (areaMajorant p t u)
      ((coordinateWiener p.N).prod (Operators.torusLaw p.N p.M)) := by
  let := coordinateWiener_probability p.N
  let : IsFiniteMeasure (Operators.torusLaw p.N p.M) := by
    rw [SFLean.Full.W.OPW001.OAINamedLawStatement_holds p.N p.M]
    infer_instance
  have hm := (measurable_areaMajorant p hp t u).stronglyMeasurable
  have ho : Integrable (fun X => ∫ w, ‖areaMajorant p t u (w, X)‖ ∂coordinateWiener p.N)
      (Operators.torusLaw p.N p.M) := by
    apply ((Lp.memLp u).norm.integrable_sq.const_mul (phaseConstant p * t)).mono'
      hm.norm.integral_prod_left'.aestronglyMeasurable
    apply ae_of_all
    intro X
    have he : (∫ w, ‖areaMajorant p t u (w, X)‖ ∂coordinateWiener p.N) =
        ∫ w, areaMajorant p t u (w, X) ∂coordinateWiener p.N := by
      apply integral_congr_ae
      exact ae_of_all _ fun w => Real.norm_of_nonneg (areaMajorant_nonneg p t u (w, X))
    rw [Real.norm_of_nonneg (integral_nonneg (fun w => norm_nonneg _)), he]
    exact areaMajorant_fibre_bound h7 p hp ht ht1 u X
  exact (integrable_prod_iff' hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun X => areaMajorant_fibre h7 p ht u X, ho⟩

theorem areaMajorant_integral_bound (h7 : N7FreeMomentStatement) (p : Problem) (hp : Valid p)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (u : Hilbert p) :
    (∫ z, areaMajorant p t u z
      ∂(coordinateWiener p.N).prod (Operators.torusLaw p.N p.M)) ≤
      phaseConstant p * t * ‖u‖ ^ 2 := by
  let := coordinateWiener_probability p.N
  let : IsFiniteMeasure (Operators.torusLaw p.N p.M) := by
    rw [SFLean.Full.W.OPW001.OAINamedLawStatement_holds p.N p.M]
    infer_instance
  have hi := areaMajorant_integrable h7 p hp ht ht1 u
  rw [integral_prod_symm _ hi]
  calc
    _ ≤ ∫ X, phaseConstant p * t * ‖u X‖ ^ 2 ∂Operators.torusLaw p.N p.M :=
      integral_mono hi.integral_prod_right
        ((Lp.memLp u).norm.integrable_sq.const_mul (phaseConstant p * t))
        (fun X => areaMajorant_fibre_bound h7 p hp ht ht1 u X)
    _ = _ := by rw [integral_const_mul, ← l2_sq_integral]

theorem surviving_phase_le_majorant (p : Problem) (hp : Valid p) (t : ℝ) (u : Hilbert p)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) (X : State p)
    (hw : ∀ d, w d Paths.zeroTime = 0) :
    (survival p).indicator (fun x : Path p =>
      (inner ℝ p.field (pathArea p x)) ^ 2 * ‖u (x Paths.zeroTime)‖ ^ 2)
        (trajectory p t w X) ≤ areaMajorant p t u (w, X) := by
  classical
  have hinit : trajectory p t w X Paths.zeroTime = X := by
    ext i c
    simp [trajectory, hw]
  by_cases hx : trajectory p t w X ∈ survival p
  · have hX : X ∈ p.domain := hinit ▸ hx Paths.zeroTime
    rw [indicator_of_mem hx]
    have ha : pathArea p (trajectory p t w X) =
        ∑ i, rawParticleArea p.N t (Paths.representative p.N p.M X) p.center i w := by
      unfold pathArea
      rw [chart_trajectory p hp t w X hw hx]
      rfl
    rw [ha, hinit]
    simp only [areaMajorant, ite_eq_left hX]
    exact mul_le_mul_of_nonneg_right (inner_sum_sq_le _ _ _) (sq_nonneg _)
  · rw [indicator_of_notMem hx]
    exact areaMajorant_nonneg p t u (w, X)

theorem surviving_phase_moment (h7 : N7FreeMomentStatement) (p : Problem) (hp : Valid p)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (u : Hilbert p) :
    let f := (survival p).indicator (fun x : Path p =>
      (inner ℝ p.field (pathArea p x)) ^ 2 * ‖u (x Paths.zeroTime)‖ ^ 2)
    Integrable f (freeLaw p t) ∧ (∫ x, f x ∂freeLaw p t) ≤ phaseConstant p * t * ‖u‖ ^ 2 := by
  let := coordinateWiener_probability p.N
  let : IsFiniteMeasure (Operators.torusLaw p.N p.M) := by
    rw [SFLean.Full.W.OPW001.OAINamedLawStatement_holds p.N p.M]
    infer_instance
  let f := (survival p).indicator (fun x : Path p =>
    (inner ℝ p.field (pathArea p x)) ^ 2 * ‖u (x Paths.zeroTime)‖ ^ 2)
  have hf : Measurable f := measurable_surviving_phase p hp u
  have htraj : Measurable (fun z : (Paths.Direction p.N → C(Paths.Time, ℝ)) × State p =>
      trajectory p t z.1 z.2) := (OAI.HardSphere.freeTrajectory_continuous p.N p.M t).measurable
  have hnonneg (x : Path p) : 0 ≤ f x := by
    classical
    dsimp only [f]
    apply indicator_nonneg
    intro x _
    positivity
  have hz : ∀ᵐ w ∂coordinateWiener p.N, ∀ d, w d Paths.zeroTime = 0 :=
    OAI.HardSphere.coordinateWiener_initial_zero p.N
  have hmajor : ∀ᵐ z ∂(coordinateWiener p.N).prod (Operators.torusLaw p.N p.M),
      f (trajectory p t z.1 z.2) ≤ areaMajorant p t u z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz] with z hz
    exact surviving_phase_le_majorant p hp t u z.1 z.2 hz
  have hF := areaMajorant_integrable h7 p hp ht ht1 u
  have hcomp : Integrable (fun z => f (trajectory p t z.1 z.2))
      ((coordinateWiener p.N).prod (Operators.torusLaw p.N p.M)) := by
    apply hF.mono' (hf.comp htraj).aestronglyMeasurable
    filter_upwards [hmajor] with z hz
    change ‖f (trajectory p t z.1 z.2)‖ ≤ areaMajorant p t u z
    rw [Real.norm_of_nonneg (hnonneg _)]
    exact hz
  have hint : Integrable f (freeLaw p t) :=
    (integrable_map_measure hf.aestronglyMeasurable htraj.aemeasurable).2 hcomp
  refine ⟨hint, ?_⟩
  change (∫ x, f x ∂freeLaw p t) ≤ phaseConstant p * t * ‖u‖ ^ 2
  rw [freeLaw, integral_map htraj.aemeasurable hf.aestronglyMeasurable]
  exact (integral_mono_ae hcomp hF hmajor).trans
    (areaMajorant_integral_bound h7 p hp ht ht1 u)

theorem survivingPhaseMoment : N13SurvivingPhaseMomentStatement := by
  intro h7 _h8 p hp
  refine ⟨phaseConstant p, phaseConstant_nonneg p, ?_⟩
  intro n u t ht ht1
  exact surviving_phase_moment h7 (bufferedProblem p n) (buffered_valid p hp n) ht ht1 u

theorem N13PhaseReflectionStatement_holds : SFLean.Full.Magnetic.N13PhaseReflectionStatement :=
  phaseReflection_of_survivingMoment survivingPhaseMoment

end SFLean.Full.W.MGX052
