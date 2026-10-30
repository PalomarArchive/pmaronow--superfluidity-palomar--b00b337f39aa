module

public import SFLean.Full.NCRI.BridgeNodes
public import OAI.Analysis.HardSphere.Bridges.BridgeResidual

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LNX013

open SFLean.Full.NCRI

lemma wiener_eq : SFLean.Full.Defs.Paths.wiener = OAI.HardSphere.Wiener.wiener := by
  rfl

lemma scalar_bridge_eq :
    SFLean.Full.Defs.Paths.bridgeLaw = OAI.HardSphere.Wiener.bridgeLaw := by
  unfold SFLean.Full.Defs.Paths.bridgeLaw OAI.HardSphere.Wiener.bridgeLaw
  congr 1
  funext w
  change OAI.HardSphere.Wiener.path w -
    OAI.HardSphere.Wiener.path w 1 • OAI.HardSphere.Wiener.linearPath = _
  rw [OAI.HardSphere.Wiener.path_at_one, OAI.HardSphere.Wiener.path_decomposition]
  abel

lemma scalar_bridge_tail :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ R : ℝ, 0 ≤ R →
      SFLean.Full.Defs.Paths.bridgeLaw {w | R ≤ ‖w‖} ≤
        ENNReal.ofReal (M*Real.exp (-c*R^2)) := by
  rw [scalar_bridge_eq]
  obtain ⟨c, hc, hi⟩ := ProbabilityTheory.IsGaussian.exists_integrable_exp_sq
    OAI.HardSphere.Wiener.bridgeLaw
  let M := (∫ w, Real.exp (c*‖w‖^2) ∂OAI.HardSphere.Wiener.bridgeLaw) + 1
  have hI : 0 ≤ ∫ w, Real.exp (c*‖w‖^2) ∂OAI.HardSphere.Wiener.bridgeLaw :=
    integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hM : 0 < M := by
    dsimp [M]
    linarith
  refine ⟨c, M, hc, hM, ?_⟩
  intro R hR
  have hsub : {w : C(Time, ℝ) | R ≤ ‖w‖} ⊆
      {w | ENNReal.ofReal (Real.exp (c*R^2)) ≤
        ENNReal.ofReal (Real.exp (c*‖w‖^2))} := by
    intro w hw
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hw 2) hc.le))
  apply (measure_mono hsub).trans
  have hm : Measurable (fun w : C(Time, ℝ) => ENNReal.ofReal (Real.exp (c*‖w‖^2))) :=
    by fun_prop
  have hh := meas_ge_le_lintegral_div (μ := OAI.HardSphere.Wiener.bridgeLaw)
    hm.aemeasurable (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos (c*R^2))))
    ENNReal.ofReal_ne_top
  apply hh.trans
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun _ => (Real.exp_pos _).le)), div_eq_mul_inv,
    ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
    ← ENNReal.ofReal_mul hI]
  apply ENNReal.ofReal_le_ofReal
  dsimp [M]
  rw [show -(c*R^2) = -c*R^2 by ring]
  nlinarith [Real.exp_pos (-c*R^2)]

lemma norm_of_coordinate_bound (x : R3) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ j, |x j| ≤ B) : ‖x‖ ≤ 3*B := by
  have hs : ‖x‖^2 ≤ 3*B^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _j : Fin 3, B^2 := Finset.sum_le_sum fun j _ => by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hx j)
      _ = _ := by simp
  nlinarith [norm_nonneg x]

lemma pin_bound (f : C(Time, ℝ)) (s : Time) : |pin f s| ≤ 3*‖f‖ := by
  have h (u : Time) : |f u| ≤ ‖f‖ := f.norm_coe_le_norm u
  change |f s - f 0 * (1-s.val) - f 1*s.val| ≤ _
  have h0 : |f 0 * (1-s.val)| ≤ ‖f‖ := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr s.property.2)]
    exact (mul_le_mul_of_nonneg_left (by linarith [s.property.1] : 1-s.val ≤ 1)
      (abs_nonneg (f 0))).trans (by simpa using h 0)
  have h1 : |f 1 * s.val| ≤ ‖f‖ := by
    rw [abs_mul, abs_of_nonneg s.property.1]
    exact (mul_le_mul_of_nonneg_left s.property.2 (abs_nonneg (f 1))).trans
      (by simpa using h 1)
  have hh := (abs_sub (f s - f 0*(1-s.val)) (f 1*s.val)).trans
    (add_le_add (abs_sub (f s) (f 0*(1-s.val))) le_rfl)
  linarith [h s]

lemma leg_bound (t : ℝ) (y u v : R3) (w : Noise3) {R : ℝ} (hR : 0 ≤ R)
    (hy : dist y v ≤ 3) (hu : dist u v ≤ 3) (hw : ∀ j, ‖w j‖ ≤ R) (s : Time) :
    dist (leg t y u w s) v ≤ 3+9*Real.sqrt (2*t)*R := by
  let n : R3 := WithLp.toLp 2 (fun j => pin (w j) s)
  have hn : ‖n‖ ≤ 9*R := by
    have hh := norm_of_coordinate_bound n (by positivity : 0 ≤ 3*R)
      (fun j => (pin_bound (w j) s).trans (by nlinarith [hw j]))
    linarith
  have he : leg t y u w s-v =
      (1-s.val) • (y-v) + s.val • (u-v) + Real.sqrt (2*t) • n := by
    change (1-s.val) • y + s.val • u + Real.sqrt (2*t) • n - v = _
    module
  rw [dist_eq_norm, he]
  calc
    _ ≤ ‖(1-s.val) • (y-v) + s.val • (u-v)‖ + ‖Real.sqrt (2*t) • n‖ := norm_add_le _ _
    _ ≤ (‖(1-s.val) • (y-v)‖ + ‖s.val • (u-v)‖) + ‖Real.sqrt (2*t) • n‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = (1-s.val)*dist y v + s.val*dist u v + Real.sqrt (2*t)*‖n‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr s.property.2),
        abs_of_nonneg s.property.1, abs_of_nonneg (Real.sqrt_nonneg _), dist_eq_norm]
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr s.property.2)
      have h2 := mul_le_mul_of_nonneg_left hu s.property.1
      have h3 := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg (2*t))
      nlinarith

lemma target_center_coordinate (v w : Cell) (hvw : target v w) (j : Fin 3) :
    |(w j : ℝ)-(v j : ℝ)| ≤ 1 := by
  rcases hvw with rfl | ⟨k, hw | hw⟩
  · simp
  · rw [hw]
    dsimp only
    by_cases hj : j = k <;> simp [hj]
  · rw [hw]
    dsimp only
    by_cases hj : j = k <;> simp [hj]

lemma cell_target_bound (v w : Cell) (hvw : target v w) (x : R3) (hx : x ∈ cell w) :
    dist x (center v) ≤ 3 := by
  have hcoord (j : Fin 3) : |(x-center v) j| ≤ (3/2 : ℝ) := by
    have hc : |x j - (w j : ℝ)| ≤ 1/2 := by
      rw [abs_le]
      constructor <;> linarith [(hx j).1, (hx j).2]
    have ht := target_center_coordinate v w hvw j
    change |x j - (v j : ℝ)| ≤ _
    have := abs_add_le (x j-(w j : ℝ)) ((w j : ℝ)-(v j : ℝ))
    rw [sub_add_sub_cancel] at this
    linarith
  have hs : ‖x-center v‖^2 ≤ 3*(3/2 : ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _j : Fin 3, (3/2 : ℝ)^2 := Finset.sum_le_sum fun j _ => by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (hcoord j)
      _ = _ := by simp
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x-center v)]

lemma noise3_tail (c M R : ℝ)
    (htail : SFLean.Full.Defs.Paths.bridgeLaw {f | R ≤ ‖f‖} ≤
      ENNReal.ofReal (M*Real.exp (-c*R^2))) :
    noise3 {w | ∃ j : Fin 3, R ≤ ‖w j‖} ≤
      3*ENNReal.ofReal (M*Real.exp (-c*R^2)) := by
  unfold noise3
  rw [scalar_bridge_eq] at htail ⊢
  have he : {w : Noise3 | ∃ j : Fin 3, R ≤ ‖w j‖} =
      ⋃ j : Fin 3, {w | R ≤ ‖w j‖} := by ext w; simp
  rw [he]
  apply (measure_iUnion_fintype_le _ _).trans
  calc
    _ ≤ ∑ _j : Fin 3, ENNReal.ofReal (M*Real.exp (-c*R^2)) := by
      apply Finset.sum_le_sum
      intro j _
      have hp := measurePreserving_eval (fun _ : Fin 3 => OAI.HardSphere.Wiener.bridgeLaw) j
      have hE : MeasurableSet {f : C(Time, ℝ) | R ≤ ‖f‖} := by measurability
      exact (hp.measure_preimage hE.nullMeasurableSet).le.trans htail
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

lemma noise3_eq : noise3 = Measure.pi (fun _ : Fin 3 => OAI.HardSphere.Wiener.bridgeLaw) := by
  unfold noise3
  rw [scalar_bridge_eq]

lemma trialPath_measurable (t : ℝ) (y z u : R3) : Measurable (trialPath t y z u) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Noise3 × Noise3) × Time => trialPath t y z u p.1 p.2)
  simp only [trialPath, leg, ContinuousMap.coe_mk]
  unfold pin leftTime rightTime reverseTime
  fun_prop

lemma escape_measurable (v : R3) :
    MeasurableSet {p : Path | ∃ a : Time, 10 < dist (p a) v} := by
  have he : {p : Path | ∃ a : Time, 10 < dist (p a) v} =
      ⋃ a : Time, {p | 10 < dist (p a) v} := by ext p; simp
  rw [he]
  exact (isOpen_iUnion fun a => isOpen_lt continuous_const (by fun_prop)).measurableSet

lemma trial_confined_of_noise (t : ℝ) (ht : 0 < t) (y z u v : R3)
    (hy : dist y v ≤ 3) (hz : dist z v ≤ 3) (hu : dist u v ≤ 3)
    (w : Noise3 × Noise3)
    (h1 : ∀ j, ‖w.1 j‖ ≤ 1/(18*Real.sqrt (2*t)))
    (h2 : ∀ j, ‖w.2 j‖ ≤ 1/(18*Real.sqrt (2*t))) (a : Time) :
    dist (trialPath t y z u w a) v ≤ 10 := by
  have hs : 0 < Real.sqrt (2*t) := Real.sqrt_pos.mpr (by positivity)
  have hscale : 9*Real.sqrt (2*t)*(1/(18*Real.sqrt (2*t))) = (1/2 : ℝ) := by
    field_simp
    norm_num
  have hl := leg_bound t y u v w.1 (by positivity) hy hu h1 (leftTime a)
  have hr := leg_bound t z u v w.2 (by positivity) hz hu h2 (reverseTime (rightTime a))
  rw [hscale] at hl hr
  have he : trialPath t y z u w a - v =
      ((leg t y u w.1 (leftTime a)-v) +
        (leg t z u w.2 (reverseTime (rightTime a))-v)) - (u-v) := by
    dsimp only [trialPath, ContinuousMap.coe_mk]
    abel
  rw [dist_eq_norm, he]
  have hn := (norm_sub_le
    ((leg t y u w.1 (leftTime a)-v) +
      (leg t z u w.2 (reverseTime (rightTime a))-v)) (u-v)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
  rw [dist_eq_norm] at hl hr hu
  linarith

theorem FreeConfinementStatement_holds : SFLean.Full.NCRI.FreeConfinementStatement := by
  obtain ⟨c, M, hc, hM, htail⟩ := scalar_bridge_tail
  refine ⟨6*M, c/648, by positivity, by positivity, ?_⟩
  intro t ht v w hvw y hy z hz u hu
  have htpos : 0 < t := ht.1
  have hy' := cell_target_bound v v (Or.inl rfl) y hy
  have hu' := cell_target_bound v w hvw u hu
  let R := 1/(18*Real.sqrt (2*t))
  have hR : 0 < R := by dsimp [R]; positivity
  let E : Set Noise3 := {w | ∃ j : Fin 3, R ≤ ‖w j‖}
  have hE := noise3_tail c M R (htail R hR.le)
  have h1 : (noise3.prod noise3) (E ×ˢ univ) ≤
      3*ENNReal.ofReal (M*Real.exp (-c*R^2)) := by
    rw [noise3_eq, Measure.prod_prod, measure_univ, mul_one]
    simpa only [noise3_eq] using hE
  have h2 : (noise3.prod noise3) (univ ×ˢ E) ≤
      3*ENNReal.ofReal (M*Real.exp (-c*R^2)) := by
    rw [noise3_eq, Measure.prod_prod, measure_univ, one_mul]
    simpa only [noise3_eq] using hE
  have hsub : (trialPath t y z u) ⁻¹' {p | ∃ a : Time, 10 < dist (p a) (center v)} ⊆
      (E ×ˢ univ) ∪ (univ ×ˢ E) := by
    rintro q ⟨a, ha⟩
    by_contra hn
    have hq1 : ∀ j, ‖q.1 j‖ ≤ R := by
      intro j
      by_contra hj
      exact hn (Or.inl ⟨⟨j, (not_le.mp hj).le⟩, mem_univ _⟩)
    have hq2 : ∀ j, ‖q.2 j‖ ≤ R := by
      intro j
      by_contra hj
      exact hn (Or.inr ⟨mem_univ _, ⟨j, (not_le.mp hj).le⟩⟩)
    exact (not_lt_of_ge (trial_confined_of_noise t ht.1 y z u (center v)
      hy' hz hu' q hq1 hq2 a)) ha
  have hexp : -c*R^2 = -(c/648)/t := by
    dsimp [R]
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  unfold trial
  rw [Measure.map_apply (trialPath_measurable t y z u) (escape_measurable (center v))]
  calc
    _ ≤ (noise3.prod noise3) ((E ×ˢ univ) ∪ (univ ×ˢ E)) := measure_mono hsub
    _ ≤ (noise3.prod noise3) (E ×ˢ univ) + (noise3.prod noise3) (univ ×ˢ E) :=
      measure_union_le _ _
    _ ≤ 6*ENNReal.ofReal (M*Real.exp (-c*R^2)) :=
      (add_le_add h1 h2).trans_eq (by ring)
    _ = ENNReal.ofReal ((6*M)*Real.exp (-(c/648)/t)) := by
      rw [hexp, show (6 : ℝ≥0∞) = ENNReal.ofReal (6 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

end SFLean.Full.W.LNX013
