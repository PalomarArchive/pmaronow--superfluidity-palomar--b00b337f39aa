module

public import SFLean.W.MGX049.Weights

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX049
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem survives_of_small_path (p : Problem) (t : ℝ) (g : State p → ℂ)
    {δ B : ℝ} (hB : 0 ≤ B)
    (hδ : Metric.cthickening δ (tsupport g) ⊆ p.domain)
    (ht : 2 * Real.sqrt (2*t) * B ≤ δ) {w : Noise p}
    (hw : ∀ d, ‖w d‖ ≤ B) (X : State p)
    (hg : g (trajectory p t w X Paths.oneTime) ≠ 0) :
    trajectory p t w X ∈ survival p := by
  have hs : trajectory p t w X Paths.oneTime ∈ tsupport g := subset_closure hg
  intro s
  apply hδ
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ hs
    ((OAI.HardSphere.freeTrajectory_dist_le p.N p.M t hB hw X s Paths.oneTime).trans ht)

theorem killing_error_bound (p : Problem) (hp : Valid p) {t : ℝ} (ht : 0 ≤ t)
    (g : C(State p, ℂ)) {δ B : ℝ} (hB : 0 < B)
    (hδ : Metric.cthickening δ (tsupport g) ⊆ p.domain)
    (hBt : 2 * Real.sqrt (2*t) * (B * OAI.HardSphere.Wiener.normMultiplier) ≤ δ)
    (X : State p) :
    ‖freeAverage p t g X - killedLiftAverage p t g X‖ ≤
      Real.exp (p.bound*t) * ‖g‖ * (coordinateWiener p.N).real
        {w : Noise p | ∃ d, B * OAI.HardSphere.Wiener.normMultiplier < ‖w d‖} := by
  letI := coordinate_probability p.N
  let E : Set (Noise p) :=
    {w | ∃ d, B * OAI.HardSphere.Wiener.normMultiplier < ‖w d‖}
  have hE : MeasurableSet E := by
    have he : E = ⋃ d : Paths.Direction p.N,
        {w : Noise p | B * OAI.HardSphere.Wiener.normMultiplier < ‖w d‖} := by
      ext w
      simp [E]
    rw [he]
    exact MeasurableSet.iUnion (fun d =>
      measurableSet_lt measurable_const (measurable_pi_apply d |>.norm))
  have hi (F : Noise p × State p → ℂ) (hm : Measurable F)
      (hF : ∀ z, ‖F z‖ ≤ Real.exp (p.bound*t)) :
      Integrable (fun w => F (w, X) * g (trajectory p t w X Paths.oneTime))
        (coordinateWiener p.N) := by
    apply (integrable_const (Real.exp (p.bound*t) * ‖g‖)).mono'
    · exact ((hm.comp (measurable_id.prodMk measurable_const)).mul
        (g.continuous.measurable.comp
          (((trajectory_continuous p t).comp
            (continuous_id.prodMk continuous_const)).eval continuous_const).measurable)).aestronglyMeasurable
    · apply ae_of_all
      intro w
      rw [norm_mul]
      exact mul_le_mul (hF (w, X)) (g.norm_coe_le_norm _)
        (norm_nonneg _) (Real.exp_pos _).le
  rw [freeAverage_eq, killedLiftAverage,
    ← integral_sub (hi (freeWeight p t) (freeWeight_measurable p hp t)
      (freeWeight_bound p hp ht))
      (hi (killedWeight p t) (killedWeight_measurable p hp t)
        (killedWeight_bound p hp ht))]
  calc
    _ ≤ ∫ w, E.indicator (fun _ => Real.exp (p.bound*t) * ‖g‖) w
        ∂coordinateWiener p.N := by
      apply norm_integral_le_of_norm_le
      · exact (integrable_const _).indicator hE
      · apply ae_of_all
        intro w
        by_cases he : w ∈ E
        · rw [indicator_of_mem he]
          by_cases hx : trajectory p t w X ∈ survival p
          · rw [killedWeight, indicator_of_mem
              (show (w, X) ∈ {z : Noise p × State p |
                trajectory p t z.1 z.2 ∈ survival p} from hx), sub_self, norm_zero]
            exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
          · rw [killedWeight, indicator_of_notMem
              (show (w, X) ∉ {z : Noise p × State p |
                trajectory p t z.1 z.2 ∈ survival p} from hx), zero_mul, sub_zero,
              norm_mul]
            exact mul_le_mul (freeWeight_bound p hp ht (w, X)) (g.norm_coe_le_norm _)
              (norm_nonneg _) (Real.exp_pos _).le
        · rw [indicator_of_notMem he]
          by_cases hg : g (trajectory p t w X Paths.oneTime) = 0
          · simp only [hg, mul_zero, sub_self, norm_zero, le_refl]
          · have hw : ∀ d, ‖w d‖ ≤ B * OAI.HardSphere.Wiener.normMultiplier := by
              intro d
              exact le_of_not_gt (fun hd => he ⟨d, hd⟩)
            have hx := survives_of_small_path p t g
              (mul_nonneg hB.le OAI.HardSphere.Wiener.normMultiplier_pos.le)
              hδ hBt hw X hg
            rw [killedWeight, indicator_of_mem
              (show (w, X) ∈ {z : Noise p × State p |
                trajectory p t z.1 z.2 ∈ survival p} from hx), sub_self, norm_zero]
    _ = _ := by
      rw [integral_indicator_const _ hE]
      simp only [smul_eq_mul, mul_comm]
      rfl

theorem killing_error_order4 (p : Problem) (hp : Valid p) (g : C(State p, ℂ))
    {δ : ℝ} (hδpos : 0 < δ)
    (hδ : Metric.cthickening δ (tsupport g) ⊆ p.domain)
    {t : ℝ} (ht : 0 < t) (X : State p) :
    ‖freeAverage p t g X - killedLiftAverage p t g X‖ ≤
      Real.exp (p.bound*t) *
        (‖g‖ * OAI.HardSphere.pathTailConstant p.N *
          (2 * OAI.HardSphere.Wiener.normMultiplier / δ)^8 * 16) * t^4 := by
  let B : ℝ := δ / (2 * Real.sqrt (2*t) * OAI.HardSphere.Wiener.normMultiplier)
  have hs : 0 < Real.sqrt (2*t) := Real.sqrt_pos.2 (by positivity)
  have hB : 0 < B := div_pos hδpos
    (mul_pos (mul_pos (by norm_num) hs) OAI.HardSphere.Wiener.normMultiplier_pos)
  have hBt : 2 * Real.sqrt (2*t) * (B * OAI.HardSphere.Wiener.normMultiplier) ≤ δ := by
    dsimp [B]
    have hn := OAI.HardSphere.Wiener.normMultiplier_pos.ne'
    field_simp
    exact le_rfl
  calc
    _ ≤ Real.exp (p.bound*t) * ‖g‖ * (coordinateWiener p.N).real
        {w : Noise p | ∃ d, B * OAI.HardSphere.Wiener.normMultiplier < ‖w d‖} :=
      killing_error_bound p hp ht.le g hB hδ hBt X
    _ ≤ Real.exp (p.bound*t) * ‖g‖ *
        (OAI.HardSphere.pathTailConstant p.N * B⁻¹^8) := by
      exact mul_le_mul_of_nonneg_left (OAI.HardSphere.coordinateWiener_tail8_real p.N hB)
        (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    _ = _ := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2*t)
      dsimp [B]
      rw [inv_div]
      calc
        _ = Real.exp (p.bound*t) *
            (‖g‖ * OAI.HardSphere.pathTailConstant p.N *
              (2 * OAI.HardSphere.Wiener.normMultiplier / δ)^8) *
                (Real.sqrt (2*t)^2)^4 := by ring
        _ = _ := by rw [hsq]; ring

end SFLean.Full.W.MGX049
