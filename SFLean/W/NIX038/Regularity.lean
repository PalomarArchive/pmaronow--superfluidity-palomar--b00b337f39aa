module

public import SFLean.Full.Normal.WeakNodes
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Positive fiber mass gives Lipschitz regularity of the actual normalized orbital. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.NIX038
open SFLean.Full.Operators SFLean.Full.Normal

theorem circleLaw_finite (L : Length) : IsFiniteMeasure (circleLaw L) := by
  have : IsLocallyFiniteMeasure realLebesgue := by
    unfold realLebesgue
    infer_instance
  letI : IsFiniteMeasure (realLebesgue.restrict (Ico 0 L.val)) :=
    isFiniteMeasure_restrict.mpr
      (ne_top_of_le_ne_top isCompact_Icc.measure_ne_top
        (measure_mono Ico_subset_Icc_self))
  unfold circleLaw
  infer_instance

theorem singleLaw_finite (L : Length) : IsFiniteMeasure (singleLaw L) := by
  letI := circleLaw_finite L
  unfold singleLaw
  infer_instance

theorem torusLaw_finite (n : ℕ) (L : Length) : IsFiniteMeasure (torusLaw n L) := by
  letI := circleLaw_finite L
  unfold torusLaw
  infer_instance

theorem insert_lipschitz {n : ℕ} {L : Length} (y : Torus L) :
    LipschitzWith 1 (fun X : Configuration n L => insert X y) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [SFLean.Full.Normal.insert]
  · simpa only [SFLean.Full.Normal.insert, Fin.cons_succ] using dist_le_pi_dist X Y j

theorem tail_lipschitz {n : ℕ} {L : Length} :
    LipschitzWith 1 (tailConfiguration : Configuration (n + 1) L → Configuration n L) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact dist_le_pi_dist X Y i.succ

theorem fiber_integral_lipschitz {n : ℕ} {L : Length}
    {f : Configuration (n + 1) L → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hi : ∀ X, Integrable (fun y => f (insert X y)) (singleLaw L)) :
    ∃ C : ℝ≥0, LipschitzWith C (fun X => ∫ y, f (insert X y) ∂singleLaw L) := by
  letI := singleLaw_finite L
  let M : ℝ≥0 := ⟨(singleLaw L).real univ, measureReal_nonneg⟩
  refine ⟨K * M, LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
  rw [Real.dist_eq, ← integral_sub (hi X) (hi Y)]
  have hbound : ∀ᵐ y ∂singleLaw L,
      ‖f (insert X y) - f (insert Y y)‖ ≤ (K : ℝ) * dist X Y := by
    apply Filter.Eventually.of_forall
    intro y
    calc
      ‖f (insert X y) - f (insert Y y)‖ ≤
          (K : ℝ) * dist (insert X y) (insert Y y) := hf.dist_le_mul _ _
      _ ≤ (K : ℝ) * dist X Y := by
        gcongr
        simpa using (insert_lipschitz y).dist_le_mul X Y
  have hb := norm_integral_le_of_norm_le_const hbound
  change _ ≤ (K : ℝ) * (singleLaw L).real univ * dist X Y
  simpa only [Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm] using hb

theorem square_lipschitz_on_compact {α : Type*} [PseudoMetricSpace α] [CompactSpace α]
    {f : α → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ C : ℝ≥0, LipschitzWith C (fun x => f x ^ 2) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hs : ContDiffOn ℝ 1 (fun t : ℝ => t ^ 2) (Icc (-B) B) :=
    (contDiff_id.pow 2).contDiffOn
  obtain ⟨C, hC⟩ := hs.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  refine ⟨C * K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hx : f x ∈ Icc (-B) B := abs_le.mp (hB x (mem_univ x))
  have hy : f y ∈ Icc (-B) B := abs_le.mp (hB y (mem_univ y))
  calc
    dist (f x ^ 2) (f y ^ 2) ≤ (C : ℝ) * dist (f x) (f y) := hC.dist_le_mul _ hx _ hy
    _ ≤ (C : ℝ) * ((K : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) C.coe_nonneg
    _ = (C * K : ℝ≥0) * dist x y := by simp [mul_assoc]

theorem normalized_function_lipschitz {α : Type*} [PseudoMetricSpace α] [CompactSpace α]
    {f : α → ℂ} {m : α → ℝ} {K C : ℝ≥0} {c : ℝ}
    (hf : LipschitzWith K f) (hm : LipschitzWith C m)
    (hc : 0 < c) (hlo : ∀ x, c ≤ m x) (hhi : ∀ x, m x ≤ 1) :
    ∃ D : ℝ≥0, LipschitzWith D (fun x => f x / (Real.sqrt (m x) : ℂ)) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  let S : Set (ℂ × ℝ) := Metric.closedBall 0 B ×ˢ Icc c 1
  have hs : ContDiffOn ℝ 1 (fun p : ℂ × ℝ => p.1 / (Real.sqrt p.2 : ℂ)) S := by
    intro p hp
    have hp0 : 0 < p.2 := hc.trans_le hp.2.1
    have hden : ContDiffWithinAt ℝ 1 (fun q : ℂ × ℝ => (Real.sqrt q.2 : ℂ)) S p :=
      (Complex.ofRealCLM.contDiff.comp_contDiffWithinAt
        (contDiffWithinAt_snd.sqrt hp0.ne'))
    simpa only [div_eq_mul_inv] using
      contDiffWithinAt_fst.mul (hden.fun_inv
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp0).ne'))
  obtain ⟨D, hD⟩ := hs.exists_lipschitzOnWith (by norm_num)
    ((convex_closedBall (0 : ℂ) B).prod (convex_Icc c 1))
    ((isCompact_closedBall (0 : ℂ) B).prod isCompact_Icc)
  have hmem (x : α) : (f x, m x) ∈ S :=
    ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hB x (mem_univ x),
      hlo x, hhi x⟩
  refine ⟨D * max K C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  calc
    dist (f x / (Real.sqrt (m x) : ℂ)) (f y / (Real.sqrt (m y) : ℂ)) ≤
        (D : ℝ) * dist (f x, m x) (f y, m y) := hD.dist_le_mul _ (hmem x) _ (hmem y)
    _ ≤ (D : ℝ) * ((max K C : ℝ≥0) * dist x y) :=
      mul_le_mul_of_nonneg_left ((hf.prodMk hm).dist_le_mul x y) D.coe_nonneg
    _ = (D * max K C : ℝ≥0) * dist x y := by simp [mul_assoc]

@[simp] theorem tail_insert {n : ℕ} {L : Length} (X : Configuration n L) (y : Torus L) :
    tailConfiguration (insert X y) = X := by
  funext i
  rfl

@[simp] theorem insert_head {n : ℕ} {L : Length} (X : Configuration n L) (y : Torus L) :
    insert X y 0 = y := rfl

theorem orbitalMass_lipschitz {n : ℕ} {L : Length} {a : ℝ} {K : ℝ≥0}
    (hr : LipschitzWith K (rawFunction n L a))
    (hi : ∀ X, Integrable (fun y => rawOrbital n L a X y ^ 2) (singleLaw L)) :
    ∃ C : ℝ≥0, LipschitzWith C (orbitalMass n L a) := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  have hr' : LipschitzWith K
      (fun Z : Configuration (n + 1) L => rawOrbital n L a (tailConfiguration Z) (Z 0)) := by
    apply LipschitzWith.of_dist_le_mul
    intro Z W
    simpa only [rawFunction, Complex.isometry_ofReal.dist_eq] using hr.dist_le_mul Z W
  obtain ⟨C, hC⟩ := square_lipschitz_on_compact hr'
  obtain ⟨D, hD⟩ := fiber_integral_lipschitz hC (by
    intro X
    simpa only [tail_insert, insert_head] using hi X)
  refine ⟨D, ?_⟩
  change LipschitzWith D (fun X => ∫ y, rawOrbital n L a X y ^ 2 ∂singleLaw L)
  simpa only [tail_insert, insert_head] using hD

theorem orbitalMass_pos (hm : OrbitalMassStatement) {n : ℕ} {L : Length} {a : ℝ}
    (ha : 0 < a) (he : exclusion n L a < 1) (X : Configuration n L) :
    0 < orbitalMass n L a X :=
  (sub_pos.mpr he).trans_le (hm n L a ha he X).2.1

theorem orbitalFunction_lipschitz (hm : OrbitalMassStatement)
    {n : ℕ} {L : Length} {a : ℝ} {K : ℝ≥0}
    (ha : 0 < a) (he : exclusion n L a < 1) (hr : LipschitzWith K (rawFunction n L a)) :
    ∃ C : ℝ≥0, LipschitzWith C (orbitalFunction n L a) := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  obtain ⟨C, hC⟩ := orbitalMass_lipschitz hr (fun X => (hm n L a ha he X).1)
  have htail : LipschitzWith C
      (fun Z : Configuration (n + 1) L => orbitalMass n L a (tailConfiguration Z)) := by
    change LipschitzWith C (orbitalMass n L a ∘ tailConfiguration)
    simpa only [mul_one] using hC.comp (tail_lipschitz (n := n) (L := L))
  obtain ⟨D, hD⟩ := normalized_function_lipschitz hr htail (sub_pos.mpr he)
    (fun Z => (hm n L a ha he (tailConfiguration Z)).2.1)
    (fun Z => (hm n L a ha he (tailConfiguration Z)).2.2)
  refine ⟨D, ?_⟩
  change LipschitzWith D (fun Z : Configuration (n + 1) L =>
    ((rawOrbital n L a (tailConfiguration Z) (Z 0) /
      Real.sqrt (orbitalMass n L a (tailConfiguration Z)) : ℝ) : ℂ))
  simpa only [rawFunction, Complex.ofReal_div] using hD

theorem orbitalFunction_memLp (hm : OrbitalMassStatement)
    {n : ℕ} {L : Length} {a : ℝ} {K : ℝ≥0}
    (ha : 0 < a) (he : exclusion n L a < 1) (hr : LipschitzWith K (rawFunction n L a)) :
    MemLp (orbitalFunction n L a) 2 (torusLaw (n + 1) L) := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  letI := torusLaw_finite (n + 1) L
  obtain ⟨C, hC⟩ := orbitalFunction_lipschitz hm ha he hr
  exact hC.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end SFLean.Full.W.NIX038
