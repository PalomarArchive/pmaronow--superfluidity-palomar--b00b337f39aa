module

public import SFLean.Full.Contrib.AMM13.Halves
public import SFLean.W.AFC.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AMM13
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AMM13

theorem intervalTime_val {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (u : Time) :
    (intervalTime a b u).val = (1-u.val)*a+u.val*b := by
  have h0 : 0 ≤ (1-u.val)*a+u.val*b :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr u.property.2) ha.1) (mul_nonneg u.property.1 hb.1)
  have h1 : (1-u.val)*a+u.val*b ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr ha.2),
      mul_nonneg u.property.1 (sub_nonneg.mpr hb.2)]
  simp [intervalTime, clampTime, max_eq_right h0, min_eq_right h1]

theorem diameterOn_translate (v : R3) (w : SinglePath) (a b : ℝ) :
    diameterOn a b (Contrib.AMM13.translate v w) = diameterOn a b w := by
  unfold diameterOn Contrib.AMM13.translate
  apply congrArg (fun f : C(Time × Time, ℝ) => ‖f‖)
  apply ContinuousMap.ext
  intro p
  simp

theorem halfBad_measurable (s : Spatial) (q : Parameters) : MeasurableSet (halfBad s q) := by
  have hm : Measurable (halfMean q) := by
    unfold halfMean halfOscillation
    fun_prop
  have hmax : MeasurableSet {w | ∀ j, halfOscillation q j w ≤ density q^(1/12 : ℝ)} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    exact measurableSet_le (by unfold halfOscillation; fun_prop) measurable_const
  exact (hmax.inter ((measurableSet_le hm measurable_const).inter
    (measurableSet_le (AFC.diameterOn_continuous _ _).measurable measurable_const))).compl

theorem halfBad_translation (s : Spatial) (q : Parameters) :
    TranslationInvariant (halfBad s q) := by
  intro v w
  simp only [halfBad, mem_setOf_eq, halfGood, halfMean, halfOscillation,
    diameterOn_translate]

theorem diameterOn_left (w : SinglePath) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    diameterOn a b (left w) = diameterOn (a/2) (b/2) w := by
  unfold diameterOn
  apply congrArg (fun f : C(Time × Time, ℝ) => ‖f‖)
  apply ContinuousMap.ext
  intro p
  change ‖w (leftTime (intervalTime a b p.1))-w (leftTime (intervalTime a b p.2))‖ = _
  congr 2 <;> apply congrArg w <;> apply Subtype.ext
  · change (intervalTime a b p.1).val / 2 = (intervalTime (a/2) (b/2) p.1).val
    rw [intervalTime_val ha hb, intervalTime_val (by constructor <;> linarith [ha.1, ha.2])
      (by constructor <;> linarith [hb.1, hb.2])]
    ring
  · change (intervalTime a b p.2).val / 2 = (intervalTime (a/2) (b/2) p.2).val
    rw [intervalTime_val ha hb, intervalTime_val (by constructor <;> linarith [ha.1, ha.2])
      (by constructor <;> linarith [hb.1, hb.2])]
    ring

theorem diameterOn_right (w : SinglePath) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    diameterOn a b (right w) = diameterOn (1-a/2) (1-b/2) w := by
  unfold diameterOn
  apply congrArg (fun f : C(Time × Time, ℝ) => ‖f‖)
  apply ContinuousMap.ext
  intro p
  change ‖w (rightTime (intervalTime a b p.1))-w (rightTime (intervalTime a b p.2))‖ = _
  congr 2 <;> apply congrArg w <;> apply Subtype.ext
  · change 1-(intervalTime a b p.1).val / 2 =
      (intervalTime (1-a/2) (1-b/2) p.1).val
    rw [intervalTime_val ha hb, intervalTime_val (by constructor <;> linarith [ha.1, ha.2])
      (by constructor <;> linarith [hb.1, hb.2])]
    ring
  · change 1-(intervalTime a b p.2).val / 2 =
      (intervalTime (1-a/2) (1-b/2) p.2).val
    rw [intervalTime_val ha hb, intervalTime_val (by constructor <;> linarith [ha.1, ha.2])
      (by constructor <;> linarith [hb.1, hb.2])]
    ring

theorem diameterOn_swap (w : SinglePath) (a b : ℝ) :
    diameterOn a b w = diameterOn b a w := by
  have he (u : Time) : intervalTime a b u = intervalTime b a
      ⟨1-u.val, by constructor <;> linarith [u.property.1, u.property.2]⟩ := by
    unfold intervalTime
    congr 1
    ring
  apply le_antisymm <;> apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr <;> intro p
  · have h := (⟨fun v : Time × Time =>
        ‖w (intervalTime b a v.1)-w (intervalTime b a v.2)‖,
        by unfold intervalTime clampTime; fun_prop⟩ : C(Time × Time, ℝ)).norm_coe_le_norm
        (⟨1-p.1.val, by constructor <;> linarith [p.1.property.1, p.1.property.2]⟩,
         ⟨1-p.2.val, by constructor <;> linarith [p.2.property.1, p.2.property.2]⟩)
    simpa only [ContinuousMap.coe_mk, Real.norm_eq_abs, abs_norm, he] using h
  · have he' (u : Time) : intervalTime b a u = intervalTime a b
        ⟨1-u.val, by constructor <;> linarith [u.property.1, u.property.2]⟩ := by
      unfold intervalTime
      congr 1
      ring
    have h := (⟨fun v : Time × Time =>
        ‖w (intervalTime a b v.1)-w (intervalTime a b v.2)‖,
        by unfold intervalTime clampTime; fun_prop⟩ : C(Time × Time, ℝ)).norm_coe_le_norm
        (⟨1-p.1.val, by constructor <;> linarith [p.1.property.1, p.1.property.2]⟩,
         ⟨1-p.2.val, by constructor <;> linarith [p.2.property.1, p.2.property.2]⟩)
    simpa only [ContinuousMap.coe_mk, Real.norm_eq_abs, abs_norm, he'] using h

theorem diameter_half_split (w : SinglePath) :
    1 < pathDiameter w → (1/2 : ℝ) < pathDiameter (left w) ∨
      (1/2 : ℝ) < pathDiameter (right w) := by
  intro hw
  by_contra hn
  obtain ⟨hl, hr⟩ : pathDiameter (left w) ≤ (1/2:ℝ) ∧
      pathDiameter (right w) ≤ (1/2:ℝ) := by
    simpa only [not_or, not_lt] using hn
  let mid : Time := ⟨1/2, by norm_num⟩
  have hdist (a : Time) : ‖w a-w mid‖ ≤ (1/2:ℝ) := by
    by_cases ha : a.val ≤ 1/2
    · let u : Time := ⟨2*a.val, by constructor <;> linarith [a.property.1]⟩
      have hu : leftTime u = a := by apply Subtype.ext; dsimp [leftTime, u]; ring
      have hm : leftTime oneTime = mid := by apply Subtype.ext; norm_num [leftTime, mid, oneTime]
      simpa only [left, ContinuousMap.comp_apply, hu, hm] using
        (AFC.norm_sub_le_diameter (left w) u oneTime).trans hl
    · let u : Time := ⟨2*(1-a.val), by constructor <;> linarith [a.property.2]⟩
      have hu : rightTime u = a := by apply Subtype.ext; dsimp [rightTime, u]; ring
      have hm : rightTime oneTime = mid := by apply Subtype.ext; norm_num [rightTime, mid, oneTime]
      simpa only [right, ContinuousMap.comp_apply, hu, hm] using
        (AFC.norm_sub_le_diameter (right w) u oneTime).trans hr
  have hdiam : pathDiameter w ≤ 1 := by
    apply AFC.diameterOn_le _ _ _ zero_le_one
    intro a b
    calc
      ‖w a-w b‖ ≤ ‖w a-w mid‖ + ‖w mid-w b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖w a-w mid‖ + ‖w b-w mid‖ := by rw [norm_sub_rev (w mid)]
      _ ≤ 1 := by linarith [hdist a, hdist b]
  exact not_lt_of_ge hdiam hw

end SFLean.Full.W.AMM13
