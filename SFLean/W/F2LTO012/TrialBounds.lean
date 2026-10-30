module

public import SFLean.Full.Fix2.LTOR.SamplingNodes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.W.F2LTO012
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

def antipodalPath (p : SlabParams) (ω : RowPath p) : ConfigurationPath p.N (side p) :=
  ⟨fun t _ c => ω t c + (((p.K.val : ℝ)/2 : ℝ) : AddCircle (side p).val), by fun_prop⟩

def antipodalSample (p : SlabParams) (ω : RowPath p) : SlabSample p :=
  ((0, 0), (⟨id, Function.bijective_id⟩, antipodalPath p ω))

theorem antipodalSample_measurable (p : SlabParams) : Measurable (antipodalSample p) := by
  have hc : Continuous (antipodalPath p) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : RowPath p × Time =>
      fun _ c => q.1 q.2 c + (((p.K.val : ℝ)/2 : ℝ) : AddCircle (side p).val))
    fun_prop
  exact measurable_const.prodMk (measurable_const.prodMk hc.measurable)

theorem antipodal_distance (p : SlabParams) (x : Torus (side p)) :
    (p.K.val : ℝ)/2 ≤ torusDistance (side p) x
      (fun c => x c + (((p.K.val : ℝ)/2 : ℝ) : AddCircle (side p).val)) := by
  have hK : (0 : ℝ) < p.K.val := Nat.cast_pos.mpr p.K.property
  have he (c : Fin 3) :
      dist (x c) (x c + (((p.K.val : ℝ)/2 : ℝ) : AddCircle (side p).val)) =
        (p.K.val : ℝ)/2 := by
    rw [dist_eq_norm]
    simp only [sub_add_cancel_left, norm_neg]
    change ‖(((p.K.val : ℝ)/2 : ℝ) : AddCircle (p.K.val : ℝ))‖ = (p.K.val : ℝ)/2
    rw [AddCircle.norm_half_period_eq, abs_of_pos hK]
  unfold torusDistance
  apply (Real.le_sqrt (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mpr
  calc
    ((p.K.val : ℝ)/2)^2 =
        dist (x 0) (x 0 + (((p.K.val : ℝ)/2 : ℝ) : AddCircle (side p).val))^2 := by rw [he]
    _ ≤ ∑ c : Fin 3,
        dist (x c) (x c + (((p.K.val : ℝ)/2 : ℝ) : AddCircle (side p).val))^2 :=
      Finset.single_le_sum (fun c _ => sq_nonneg
        (dist (x c) (x c + (((p.K.val : ℝ)/2 : ℝ) : AddCircle (side p).val))))
          (Finset.mem_univ (0 : Fin 3))

theorem antipodal_obstacle (p : SlabParams) (hp : standing p) (i : Row p) (ω : RowPath p) :
    obstacleSuccess p (antipodalSample p ω) i ω := by
  have hK : (2000 : ℝ) ≤ p.K.val := by exact_mod_cast hp.2.2.1
  have hlocal := hp.2.2.2.2.2.2.2.1
  have hr : r p < 1 := by
    have h₁ := hlocal.2.2.2.2.2.1
    have h₂ := hlocal.2.2.2.2.2.2
    linarith
  intro k _ t
  change r p < torusDistance (side p) (ω t)
    (fun c => ω t c + (((p.K.val : ℝ)/2 : ℝ) : AddCircle (side p).val))
  exact (by linarith : r p < (p.K.val : ℝ)/2).trans_le (antipodal_distance p (ω t))

theorem cutoff_measurable (hb : TrialBorelStatementV2) (p : SlabParams)
    (hp : standing p) (v : Cell p) (i : Row p) :
    MeasurableSet {ω : RowPath p | cutoffSuccess p v ω} := by
  have hm := (hb p hp v i).1.preimage
    ((antipodalSample_measurable p).prodMk measurable_id)
  convert hm using 1
  ext ω
  exact (and_iff_left (antipodal_obstacle p hp i ω)).symm

theorem failureSum_le_add (hb : TrialBorelStatementV2) (p : SlabParams)
    (hp : standing p) (s : SlabSample p) (v : Cell p) :
    failureSumV2 p s v (fun i ω => trialSuccess p s v i ω) ≤
      failureSumV2 p s v (fun _ ω => cutoffSuccess p v ω) +
      failureSumV2 p s v (fun i ω => cutoffSuccess p v ω → obstacleSuccess p s i ω) := by
  unfold failureSumV2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  have hprod : Measurable (fun u : R3 => (s, u)) :=
    measurable_const.prodMk measurable_id
  have heval : Measurable (fun z : SlabSample p × R3 =>
      (trialLawV2 p z.1 v i z.2) {ω | ¬ cutoffSuccess p v ω}) :=
    (hb p hp v i).2 {ω | ¬ cutoffSuccess p v ω}
      (cutoff_measurable hb p hp v i).compl
  have hm := heval.comp hprod
  simp only [Function.comp_def] at hm
  calc
    _ ≤ ∫⁻ u in targetBoxV2 p v w,
        (trialLawV2 p s v i u) {ω | ¬ cutoffSuccess p v ω} +
        (trialLawV2 p s v i u) {ω | ¬ (cutoffSuccess p v ω → obstacleSuccess p s i ω)}
          ∂euclideanLebesgue := by
      apply lintegral_mono
      intro u
      calc
        _ = (trialLawV2 p s v i u) ({ω | ¬ cutoffSuccess p v ω} ∪
            {ω | ¬ (cutoffSuccess p v ω → obstacleSuccess p s i ω)}) := by
          apply congrArg (fun A : Set (RowPath p) => (trialLawV2 p s v i u) A)
          ext ω
          simp only [mem_ofPred_eq, mem_union, trialSuccess]
          tauto
        _ ≤ _ := measure_union_le _ _
    _ = _ := lintegral_add_left hm _

theorem exp_neg_div_le {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Real.exp (-c/t) ≤ t/c := by
  have hx : c/t ≤ Real.exp (c/t) := by linarith [Real.add_one_le_exp (c/t)]
  rw [neg_div, Real.exp_neg, ← one_div]
  simpa only [one_div_div, one_mul] using one_div_le_one_div_of_le (div_pos hc ht) hx

theorem density_error_eventually (Ct B : ℝ) :
    ∀ᶠ d : ℝ in atTop, Ct*d^(-12 : ℝ) + B*d^(-1/4 : ℝ) < 1/20000 := by
  have h₁ : Tendsto (fun d : ℝ => Ct*d^(-12 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 12)).const_mul Ct
  have h₂ : Tendsto (fun d : ℝ => B*d^(-1/4 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, one_div, mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).const_mul B
  have hsum : Tendsto (fun d : ℝ => Ct*d^(-12 : ℝ) + B*d^(-1/4 : ℝ))
      atTop (𝓝 0) := by simpa only [zero_add] using h₁.add h₂
  exact hsum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/20000))

theorem SmallTimeFailureStatementV2_holds (sc : SFLean.Skeleton.Spatial) :
    SFLean.Full.Fix2.LTOR.SmallTimeFailureStatementV2 sc := by
  intro hsc hfree hobs hb H hH
  obtain ⟨C, c, hC, hc, hfree⟩ := hfree hsc
  obtain ⟨Co, hCo, hobs⟩ := hobs
  have hα₀ : 0 < sc.α0 := by have := hsc.1.1; linarith
  let B : ℝ := Co*H*(2*sc.α0)
  have hB : 0 < B := mul_pos (mul_pos hCo hH) (by positivity)
  let tb : ℝ := min 1 (min (c/(40000*C)) (1/(40000*B)))
  have htb : 0 < tb := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨tb, ⟨htb, min_le_left _ _⟩, ?_⟩
  intro t ht
  have ht₁ : t ≤ 1 := ht.2.trans (min_le_left _ _)
  obtain ⟨Ct, hCt, hfree⟩ := hfree t ⟨ht.1, ht₁⟩
  have htc : t ≤ c/(40000*C) :=
    ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htB : t ≤ 1/(40000*B) :=
    ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have he : C*Real.exp (-c/t) ≤ 1/40000 := by
    calc
      _ ≤ C*(t/c) := mul_le_mul_of_nonneg_left (exp_neg_div_le hc ht.1) hC.le
      _ ≤ 1/40000 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hc).mpr
        have h := (le_div_iff₀ (by positivity : 0 < 40000*C)).mp htc
        nlinarith
  have hBt : B*t ≤ 1/40000 := by
    have h := (le_div_iff₀ (by positivity : 0 < 40000*B)).mp htB
    nlinarith
  obtain ⟨d₁, hd₁⟩ := eventually_atTop.mp (density_error_eventually Ct B)
  refine ⟨max 3 d₁, lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) (le_max_left _ _), ?_⟩
  intro p hp hp_sc hp_t hpD s hs v hv
  have hDp : 0 < D p := (by norm_num : (0 : ℝ) < 2).trans hp.2.2.2.1
  have hden := hd₁ (D p) ((le_max_right _ _).trans hpD)
  have hα : p.α ≤ 2*sc.α0 := by simpa only [hp_sc] using hp.2.2.2.2.1.2
  have hobs_le : Co*H*p.α*(p.t.val+D p^(-1/4 : ℝ)) ≤ B*(t+D p^(-1/4 : ℝ)) := by
    rw [hp_t]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hα (mul_pos hCo hH).le)
      (add_nonneg ht.1.le (Real.rpow_nonneg hDp.le _))
  have hfree_nonneg : 0 ≤ C*Real.exp (-c/t)+Ct*D p^(-12 : ℝ) :=
    add_nonneg (mul_pos hC (Real.exp_pos _)).le
      (mul_nonneg hCt (Real.rpow_nonneg hDp.le _))
  have hobs_nonneg : 0 ≤ B*(t+D p^(-1/4 : ℝ)) :=
    mul_nonneg hB.le (add_nonneg ht.1.le (Real.rpow_nonneg hDp.le _))
  have hcoef : (C*Real.exp (-c/t)+Ct*D p^(-12 : ℝ)) +
      B*(t+D p^(-1/4 : ℝ)) ≤ 1/10000 := by
    nlinarith
  calc
    _ ≤ failureSumV2 p s v (fun _ ω => cutoffSuccess p v ω) +
        failureSumV2 p s v (fun i ω => cutoffSuccess p v ω → obstacleSuccess p s i ω) :=
      failureSum_le_add hb p hp s v
    _ ≤ ENNReal.ofReal ((C*Real.exp (-c/t)+Ct*D p^(-12 : ℝ))*(sourceRows p s v).card) +
        ENNReal.ofReal (B*(t+D p^(-1/4 : ℝ))*(sourceRows p s v).card) := by
      apply add_le_add (hfree p hp hp_sc hp_t s hs v)
      exact (hobs p hp hp_sc H hH s hs v hv).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hobs_le (Nat.cast_nonneg _)))
    _ = ENNReal.ofReal (((C*Real.exp (-c/t)+Ct*D p^(-12 : ℝ)) +
        B*(t+D p^(-1/4 : ℝ)))*(sourceRows p s v).card) := by
      have hcard : (0 : ℝ) ≤ (sourceRows p s v).card := Nat.cast_nonneg _
      rw [← ENNReal.ofReal_add (mul_nonneg hfree_nonneg hcard)
        (mul_nonneg hobs_nonneg hcard)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _))

end SFLean.Full.W.F2LTO012
