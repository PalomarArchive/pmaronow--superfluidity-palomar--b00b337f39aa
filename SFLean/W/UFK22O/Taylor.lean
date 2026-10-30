module

public import SFLean.W.UFK22O.Lifts
public import SFLean.W.UFK16S.TaylorPointwise

@[expose] public section

/-! The lift series of the moment kernel and the pointwise quadratic Taylor estimate
`|K₀ - K_V - J| ≤ (M t)² K₀` for the literal periodic kernels. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK22O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

theorem markedIntegrand_time_integrable (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hb : ∀ z, |V z| ≤ M)
    (t : Duration) (X Y : Euclidean ι) :
    Integrable (Function.uncurry fun (u : Time) (noise : ι → Noise) =>
      pathWeight G (fun _ => 0) t (HFKA.periodicBridgePath ι L κ t X Y noise) *
        V (HFKA.periodicBridgePath ι L κ t X Y noise u))
      (Fix2.OP.timeLaw.prod (bridgeNoiseLaw ι)) := by
  let := timeLaw_probability
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have hm : Measurable (fun q : Time × (ι → Noise) =>
      pathWeight G (fun _ => 0) t (HFKA.periodicBridgePath ι L κ t X Y q.2) *
        V (HFKA.periodicBridgePath ι L κ t X Y q.2 q.1)) := by
    have hp : Measurable (fun q : Time × (ι → Noise) =>
        HFKA.periodicBridgePath ι L κ t X Y q.2) :=
      (HFKA.measurable_periodicBridgePath ι L κ t X Y).comp measurable_snd
    have hw : Measurable (fun q : Time × (ι → Noise) =>
        pathWeight G (fun _ => 0) t (HFKA.periodicBridgePath ι L κ t X Y q.2)) :=
      (HFKA.measurable_pathWeight G hG (fun _ => 0) measurable_const 0
        (by intro _; simp) t).comp hp
    have hev : Measurable (fun q : Time × (ι → Noise) =>
        HFKA.periodicBridgePath ι L κ t X Y q.2 q.1) :=
      ((by fun_prop : Continuous (fun r : C(Time, Periodic ι L) × Time => r.1 r.2)).measurable).comp
        (hp.prodMk measurable_fst)
    exact hw.mul (hV.comp hev)
  apply (integrable_const M).mono' hm.aestronglyMeasurable
  refine Eventually.of_forall fun q => ?_
  have hb' : ∀ p : C(Time, Periodic ι L),
      ‖pathWeight G (fun _ => 0) t p * V (p q.1)‖ ≤ M := by
    intro p
    have h0 := HFKA.pathWeight_nonneg G (fun _ => 0) t p
    have h1 := pathWeight_zero_le_one G t p
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
    calc pathWeight G (fun _ => 0) t p * |V (p q.1)| ≤ 1 * M :=
          mul_le_mul h1 (hb _) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  exact hb' (HFKA.periodicBridgePath ι L κ t X Y q.2)

theorem markedExpectation_time_integral (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hb : ∀ z, |V z| ≤ M)
    (t : Duration) (X Y : Euclidean ι) :
    ∫ u, markedExpectation ι L κ G V t u X Y ∂Fix2.OP.timeLaw =
      ∫ noise, pathWeight G (fun _ => 0) t (HFKA.periodicBridgePath ι L κ t X Y noise) *
        ∫ u, V (HFKA.periodicBridgePath ι L κ t X Y noise u) ∂Fix2.OP.timeLaw
          ∂bridgeNoiseLaw ι := by
  let := timeLaw_probability
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  unfold markedExpectation
  rw [integral_integral_swap (markedIntegrand_time_integrable κ G hG V hV M hb t X Y)]
  congr 1
  funext noise
  rw [integral_const_mul]

theorem measurable_markedExpectation_time (κ : ι → ℝ) (G : Set (Periodic ι L))
    (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V) (t : Duration)
    (X Y : Euclidean ι) :
    Measurable (fun u : Time => markedExpectation ι L κ G V t u X Y) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have hm : Measurable (fun q : Time × (ι → Noise) =>
      pathWeight G (fun _ => 0) t (HFKA.periodicBridgePath ι L κ t X Y q.2) *
        V (HFKA.periodicBridgePath ι L κ t X Y q.2 q.1)) := by
    have hp : Measurable (fun q : Time × (ι → Noise) =>
        HFKA.periodicBridgePath ι L κ t X Y q.2) :=
      (HFKA.measurable_periodicBridgePath ι L κ t X Y).comp measurable_snd
    have hw : Measurable (fun q : Time × (ι → Noise) =>
        pathWeight G (fun _ => 0) t (HFKA.periodicBridgePath ι L κ t X Y q.2)) :=
      (HFKA.measurable_pathWeight G hG (fun _ => 0) measurable_const 0
        (by intro _; simp) t).comp hp
    have hev : Measurable (fun q : Time × (ι → Noise) =>
        HFKA.periodicBridgePath ι L κ t X Y q.2 q.1) :=
      ((by fun_prop : Continuous (fun r : C(Time, Periodic ι L) × Time => r.1 r.2)).measurable).comp
        (hp.prodMk measurable_fst)
    exact hw.mul (hV.comp hev)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem momentKernel_series (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, |V z| ≤ M) (t : Duration) (x y : Periodic ι L) :
    Summable (fun k : ι → ℤ => gaussianDensity ι κ t (basePoint ι L x) (liftPoint ι L y k) *
        ∫ noise, pathWeight G (fun _ => 0) t
          (HFKA.periodicBridgePath ι L κ t (basePoint ι L x) (liftPoint ι L y k) noise) *
          (t.val * ∫ u, V (HFKA.periodicBridgePath ι L κ t (basePoint ι L x)
            (liftPoint ι L y k) noise u) ∂Fix2.OP.timeLaw) ∂bridgeNoiseLaw ι) ∧
    momentKernel ι L κ G V t x y =
      ∑' k : ι → ℤ, gaussianDensity ι κ t (basePoint ι L x) (liftPoint ι L y k) *
        ∫ noise, pathWeight G (fun _ => 0) t
          (HFKA.periodicBridgePath ι L κ t (basePoint ι L x) (liftPoint ι L y k) noise) *
          (t.val * ∫ u, V (HFKA.periodicBridgePath ι L κ t (basePoint ι L x)
            (liftPoint ι L y k) noise u) ∂Fix2.OP.timeLaw) ∂bridgeNoiseLaw ι := by
  let := timeLaw_probability
  let X := basePoint ι L x
  let Y (k : ι → ℤ) := liftPoint ι L y k
  let a (k : ι → ℤ) := gaussianDensity ι κ t X (Y k) *
    ∫ noise, pathWeight G (fun _ => 0) t (HFKA.periodicBridgePath ι L κ t X (Y k) noise)
      ∂bridgeNoiseLaw ι
  have ha := periodicMass_toReal_series κ hκ G hG (fun _ => 0) measurable_const 0 le_rfl
    (by intro _; simp) t x y
  have ha0 : ∀ k, 0 ≤ a k := fun k =>
    liftTerm_nonneg κ hκ t _ _ _ fun ω => HFKA.pathWeight_nonneg _ _ _ _
  let D (k : ι → ℤ) (u : Time) := gaussianDensity ι κ t X (Y k) *
    markedExpectation ι L κ G V t u X (Y k)
  have hDb : ∀ k u, ‖D k u‖ ≤ M * a k := by
    intro k u
    have hg := HFKA.gaussianDensity_nonneg ι κ hκ t X (Y k)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg]
    calc gaussianDensity ι κ t X (Y k) * |markedExpectation ι L κ G V t u X (Y k)| ≤
          gaussianDensity ι κ t X (Y k) * (M * ∫ noise, pathWeight G (fun _ => 0) t
            (HFKA.periodicBridgePath ι L κ t X (Y k) noise) ∂bridgeNoiseLaw ι) :=
        mul_le_mul_of_nonneg_left (markedExpectation_abs_le κ G hG V hV M hb t u X (Y k)) hg
      _ = M * a k := by ring
  have hDi : ∀ k, Integrable (D k) Fix2.OP.timeLaw := fun k =>
    (integrable_const (M * a k)).mono'
      ((measurable_markedExpectation_time κ G hG V hV t X (Y k)).const_mul _).aestronglyMeasurable
      (Eventually.of_forall (hDb k))
  have hDs : Summable (fun k => ∫ u, ‖D k u‖ ∂Fix2.OP.timeLaw) := by
    apply Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) _
      (ha.1.mul_left M)
    intro k
    have h := norm_integral_le_of_norm_le_const (μ := Fix2.OP.timeLaw)
      (f := fun u => ‖D k u‖) (C := M * a k)
      (Eventually.of_forall fun u => by rw [norm_norm]; exact hDb k u)
    simp only [Real.norm_eq_abs, probReal_univ, mul_one] at h
    exact (le_abs_self _).trans h
  have hDint : ∀ k, ∫ u, D k u ∂Fix2.OP.timeLaw =
      gaussianDensity ι κ t X (Y k) * ∫ noise, pathWeight G (fun _ => 0) t
        (HFKA.periodicBridgePath ι L κ t X (Y k) noise) *
          ∫ u, V (HFKA.periodicBridgePath ι L κ t X (Y k) noise u) ∂Fix2.OP.timeLaw
            ∂bridgeNoiseLaw ι := by
    intro k
    rw [integral_const_mul, markedExpectation_time_integral κ G hG V hV M hb t X (Y k)]
  have hc : ∀ k, |gaussianDensity ι κ t X (Y k) *
      ∫ noise, pathWeight G (fun _ => 0) t (HFKA.periodicBridgePath ι L κ t X (Y k) noise) *
        (t.val * ∫ u, V (HFKA.periodicBridgePath ι L κ t X (Y k) noise u) ∂Fix2.OP.timeLaw)
          ∂bridgeNoiseLaw ι| ≤ t.val * (M * a k) := by
    intro k
    have he : (gaussianDensity ι κ t X (Y k) *
        ∫ noise, pathWeight G (fun _ => 0) t (HFKA.periodicBridgePath ι L κ t X (Y k) noise) *
          (t.val * ∫ u, V (HFKA.periodicBridgePath ι L κ t X (Y k) noise u) ∂Fix2.OP.timeLaw)
            ∂bridgeNoiseLaw ι) = t.val * ∫ u, D k u ∂Fix2.OP.timeLaw := by
      rw [hDint k, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      congr 1
      funext noise
      ring
    rw [he, abs_mul, abs_of_pos t.property]
    apply mul_le_mul_of_nonneg_left _ t.property.le
    have h := norm_integral_le_of_norm_le_const (μ := Fix2.OP.timeLaw)
      (f := D k) (C := M * a k) (Eventually.of_forall (hDb k))
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
  refine ⟨Summable.of_norm_bounded (g := fun k => t.val * (M * a k))
    ((ha.1.mul_left M).mul_left t.val) (fun k => by rw [Real.norm_eq_abs]; exact hc k), ?_⟩
  unfold momentKernel
  have hmk : ∀ u, markedKernel ι L κ G V t u x y = ∑' k, D k u := fun u =>
    markedKernel_series κ hκ G hG V hV M hM hb t u x y
  simp_rw [hmk]
  rw [← integral_tsum_of_summable_integral_norm hDi hDs, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [hDint k, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext noise
  ring

theorem pathMomentTerm_one {X : Type} (G : Set X) (V : X → ℝ) (t : Duration)
    (p : Time → X) :
    HFKA05.pathMomentTerm G V t 1 p =
      -(pathWeight G (fun _ => 0) t p * (t.val * ∫ s, V (p s) ∂Fix2.OP.timeLaw)) := by
  rw [HFKA.pathWeight_zero]
  unfold HFKA05.pathMomentTerm
  split_ifs <;> simp

end SFLean.Full.W.UFK22O
