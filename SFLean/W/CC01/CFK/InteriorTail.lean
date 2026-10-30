module

public import SFLean.W.CC01.CFK.MotionKernel
public import OAI.Analysis.HardSphere.PathBounds.PathTailConstant

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.CFK

def ambientMotion (N : ℕ) (t : ℝ) (w : OAI.HardSphere.CoordinatePaths N)
    (X : Ambient N) (s : Paths.Time) : Ambient N :=
  F2OP008.assembleConfiguration (motion N t (Fix2.OP.configurationStart X) w s)

def freeAverage (N : ℕ) (t : ℝ) (g : Ambient N → ℂ) (X : Ambient N) : ℂ :=
  ∫ w, g (ambientMotion N t w X 1) ∂OAI.HardSphere.coordinateWiener N

def dimensionBound (N : ℕ) : ℝ := Fintype.card (Direction N) + 1

theorem dimensionBound_pos (N : ℕ) : 0 < dimensionBound N := by
  unfold dimensionBound
  positivity

theorem ambient_norm_le_sum (N : ℕ) (X : Ambient N) : ‖X‖ ≤ ∑ p, ‖X p‖ := by
  calc
    _ = ‖∑ p, (EuclideanSpace.basisFun (Direction N) ℝ).repr X p •
        EuclideanSpace.basisFun (Direction N) ℝ p‖ := by
      rw [(EuclideanSpace.basisFun (Direction N) ℝ).sum_repr]
    _ ≤ ∑ p, ‖(EuclideanSpace.basisFun (Direction N) ℝ).repr X p •
        EuclideanSpace.basisFun (Direction N) ℝ p‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul]

theorem ambientMotion_dist_le (N : ℕ) (t : ℝ) (X : Ambient N)
    (w : OAI.HardSphere.CoordinatePaths N) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ p, ‖w p‖ ≤ B) (s r : Paths.Time) :
    dist (ambientMotion N t w X s) (ambientMotion N t w X r) ≤
      2 * Real.sqrt (2 * t) * (dimensionBound N * B) := by
  rw [dist_eq_norm]
  apply (ambient_norm_le_sum N _).trans
  have hp (p : Direction N) :
      ‖(ambientMotion N t w X s - ambientMotion N t w X r) p‖ ≤
        2 * Real.sqrt (2 * t) * B := by
    have he : (ambientMotion N t w X s - ambientMotion N t w X r) p =
        Real.sqrt (2 * t) * (w p s - w p r) := by
      change (X p + Real.sqrt (2 * t) * w p s) -
        (X p + Real.sqrt (2 * t) * w p r) = _
      ring
    rw [he, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt (2 * t) * (B + B) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
          ((w p).norm_coe_le_norm s |>.trans (hw p))
          ((w p).norm_coe_le_norm r |>.trans (hw p)))) (Real.sqrt_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ _p : Direction N, 2 * Real.sqrt (2 * t) * B := Finset.sum_le_sum fun p _ => hp p
    _ ≤ 2 * Real.sqrt (2 * t) * (dimensionBound N * B) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dimensionBound]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * t)) hB]

theorem observable_eq_free_of_small_path (N : ℕ) (U : Set R3) (a t : ℝ)
    (g : Ambient N → ℂ) (δ B : ℝ) (hB : 0 ≤ B)
    (hδ : Metric.cthickening δ (tsupport g) ⊆ containerAllowed N U a)
    (ht : 2 * Real.sqrt (2 * t) * (dimensionBound N * B) ≤ δ)
    (w : OAI.HardSphere.CoordinatePaths N) (hw : ∀ p, ‖w p‖ ≤ B) (X : Ambient N) :
    observable N U a g (motion N t (Fix2.OP.configurationStart X) w) =
      g (ambientMotion N t w X 1) := by
  by_cases hg : g (ambientMotion N t w X 1) = 0
  · by_cases hs : motion N t (Fix2.OP.configurationStart X) w ∈
        Paths.containerSurvives N Fix2.OP.unitLength a U
    · exact indicator_of_mem hs _
    · simp only [observable, indicator_of_notMem hs, hg]
  · have hs : motion N t (Fix2.OP.configurationStart X) w ∈
        Paths.containerSurvives N Fix2.OP.unitLength a U := by
      intro s
      have ha : ambientMotion N t w X s ∈ containerAllowed N U a := hδ
        (Metric.mem_cthickening_of_dist_le _ _ _ _ (subset_closure hg)
          ((ambientMotion_dist_le N t X w B hB hw s 1).trans ht))
      simpa only [ambientMotion, F2OP008.configurationStart_assemble] using
        (F2OP008.configurationStart_allowed N U a _).mpr ha
    exact indicator_of_mem hs _

theorem average_free_bound (N : ℕ) (U : Set R3) (a t : ℝ) (hU : IsOpen U)
    (g : Ambient N → ℂ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C)
    (hgC : ∀ X, ‖g X‖ ≤ C) (δ B : ℝ) (hB : 0 < B)
    (hδ : Metric.cthickening δ (tsupport g) ⊆ containerAllowed N U a)
    (ht : 2 * Real.sqrt (2 * t) * (dimensionBound N * (B * OAI.HardSphere.Wiener.normMultiplier)) ≤ δ)
    (X : Ambient N) :
    ‖motionAverage N U a t g X - freeAverage N t g X‖ ≤
      C * (OAI.HardSphere.coordinateWiener N).real
        {w | ∃ p, B * OAI.HardSphere.Wiener.normMultiplier < ‖w p‖} := by
  let E : Set (OAI.HardSphere.CoordinatePaths N) :=
    {w | ∃ p, B * OAI.HardSphere.Wiener.normMultiplier < ‖w p‖}
  have hE : MeasurableSet E := by
    have he : E = ⋃ p : Direction N,
        {w : OAI.HardSphere.CoordinatePaths N | B * OAI.HardSphere.Wiener.normMultiplier < ‖w p‖} := by
      ext w
      simp only [E, mem_ofPred_eq, mem_iUnion]
    rw [he]
    exact MeasurableSet.iUnion fun p => measurableSet_lt measurable_const (measurable_pi_apply p |>.norm)
  have hm : Measurable (fun w => g (ambientMotion N t w X 1)) := by
    apply hg.comp
    exact ((F2OP008.continuous_assembleConfiguration N).comp
      ((continuous_eval_const (1 : Paths.Time)).comp ((motion_continuous N t).comp
        (continuous_const.prodMk continuous_id)))).measurable
  have hf : Integrable (fun w => g (ambientMotion N t w X 1))
      (OAI.HardSphere.coordinateWiener N) :=
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun w => hgC _)
  have hk : Integrable (fun w => observable N U a g
      (motion N t (Fix2.OP.configurationStart X) w)) (OAI.HardSphere.coordinateWiener N) :=
    Integrable.of_bound (((observable_measurable N U a hU g hg).comp
      ((motion_continuous N t).comp (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable)
      C (Eventually.of_forall fun w => observable_bound N U a g C hC hgC _)
  rw [motionAverage, freeAverage, ← integral_sub hk hf]
  calc
    _ ≤ ∫ w, E.indicator (fun _ => C) w ∂OAI.HardSphere.coordinateWiener N := by
      apply norm_integral_le_of_norm_le ((integrable_const C).indicator hE)
      apply Eventually.of_forall
      intro w
      by_cases he : w ∈ E
      · rw [indicator_of_mem he]
        by_cases hs : motion N t (Fix2.OP.configurationStart X) w ∈
            Paths.containerSurvives N Fix2.OP.unitLength a U
        · simpa only [observable, indicator_of_mem hs, ambientMotion, sub_self, norm_zero] using hC
        · simpa only [observable, indicator_of_notMem hs, zero_sub, norm_neg] using
            hgC (ambientMotion N t w X 1)
      · rw [indicator_of_notMem he]
        have hw : ∀ p, ‖w p‖ ≤ B * OAI.HardSphere.Wiener.normMultiplier :=
          fun p => le_of_not_gt fun h => he ⟨p, h⟩
        rw [observable_eq_free_of_small_path N U a t g δ _
          (mul_nonneg hB.le OAI.HardSphere.Wiener.normMultiplier_pos.le) hδ ht w hw X,
          sub_self, norm_zero]
    _ = _ := by
      rw [integral_indicator_const _ hE]
      simp only [smul_eq_mul, mul_comm]
      rfl

theorem average_free_order4 (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (g : Ambient N → ℂ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C)
    (hgC : ∀ X, ‖g X‖ ≤ C) (δ : ℝ) (hδpos : 0 < δ)
    (hδ : Metric.cthickening δ (tsupport g) ⊆ containerAllowed N U a)
    (t : ℝ) (ht : 0 < t) (X : Ambient N) :
    ‖motionAverage N U a t g X - freeAverage N t g X‖ ≤
      (C * OAI.HardSphere.pathTailConstant N *
        (2 * dimensionBound N * OAI.HardSphere.Wiener.normMultiplier / δ)^8 * 16) * t^4 := by
  let B := δ / (2 * Real.sqrt (2 * t) * dimensionBound N * OAI.HardSphere.Wiener.normMultiplier)
  have hs : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by positivity)
  have hd := dimensionBound_pos N
  have hn := OAI.HardSphere.Wiener.normMultiplier_pos
  have hB : 0 < B := by dsimp [B]; positivity
  have hBt : 2 * Real.sqrt (2 * t) *
      (dimensionBound N * (B * OAI.HardSphere.Wiener.normMultiplier)) ≤ δ := by
    dsimp [B]
    field_simp
    exact le_rfl
  calc
    _ ≤ C * (OAI.HardSphere.coordinateWiener N).real
        {w | ∃ p, B * OAI.HardSphere.Wiener.normMultiplier < ‖w p‖} :=
      average_free_bound N U a t hU g hg C hC hgC δ B hB hδ hBt X
    _ ≤ C * (OAI.HardSphere.pathTailConstant N * B⁻¹^8) :=
      mul_le_mul_of_nonneg_left (OAI.HardSphere.coordinateWiener_tail8_real N hB) hC
    _ = _ := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2 * t)
      dsimp [B]
      rw [inv_div]
      calc
        _ = C * OAI.HardSphere.pathTailConstant N *
            (2 * dimensionBound N * OAI.HardSphere.Wiener.normMultiplier / δ)^8 *
              (Real.sqrt (2 * t)^2)^4 := by ring
        _ = _ := by rw [hsq]; ring

end SFLean.Full.W.CC01.CFK
