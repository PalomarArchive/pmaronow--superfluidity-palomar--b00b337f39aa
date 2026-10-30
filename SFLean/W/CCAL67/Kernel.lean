module

public import SFLean.Full.Contrib.CCAL67.Model
public import SFLean.W.HFKA.BridgeWeights
public import SFLean.W.THW005.FormPair

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL67
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL67
open SFLean.Full.Contrib.BHYP

theorem measurable_jointBridge (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (t : Defs.Paths.Duration) :
    Measurable (fun z : (Euclidean ι × Euclidean ι) × (ι → Defs.Paths.Noise) =>
      HFKA.euclideanBridgePath ι κ t z.1.1 z.1.2 z.2) := by
  let F (z : (Euclidean ι × Euclidean ι) × (ι → C(Defs.Paths.Time, ℝ))) :
      C(Defs.Paths.Time, Euclidean ι) :=
    ⟨fun s => WithLp.toLp 2 (fun i => z.1.1 i + s.val * (z.1.2 i - z.1.1 i) +
      Real.sqrt (2 * κ i * t.val) * z.2 i s), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z :
      ((Euclidean ι × Euclidean ι) × (ι → C(Defs.Paths.Time, ℝ))) × Defs.Paths.Time =>
        WithLp.toLp 2 (fun i => z.1.1.1 i + z.2.val * (z.1.1.2 i - z.1.1.1 i) +
          Real.sqrt (2 * κ i * t.val) * z.1.2 i z.2))
    fun_prop
  exact hF.measurable.comp (measurable_fst.prodMk
    (Measurable.of_eval fun i => Defs.Paths.measurable_bridge.comp
      ((measurable_pi_apply i).comp measurable_snd)))

theorem measurable_euclideanKernel_real (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (G : Set (Euclidean ι)) (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hb : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) :
    Measurable (fun z : Euclidean ι × Euclidean ι =>
      (euclideanKernel ι κ G V t z.1 z.2).re) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have hw := (HFKA.measurable_pathWeight G hG V hV M hb t).comp
    (measurable_jointBridge ι κ t)
  have hi : Measurable (fun z : Euclidean ι × Euclidean ι =>
      ∫ noise, pathWeight G V t (bridgePoint ι κ t z.1 z.2 noise)
        ∂bridgeNoiseLaw ι) :=
    hw.stronglyMeasurable.integral_prod_right'.measurable
  have hg : Measurable (fun z : Euclidean ι × Euclidean ι =>
      gaussianDensity ι κ t z.1 z.2) := by
    unfold gaussianDensity
    fun_prop
  change Measurable (fun z : Euclidean ι × Euclidean ι =>
    gaussianDensity ι κ t z.1 z.2 *
      ∫ noise, pathWeight G V t (bridgePoint ι κ t z.1 z.2 noise) ∂bridgeNoiseLaw ι)
  exact hg.mul hi

theorem euclideanKernel_real_nonneg (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι))
    (V : Euclidean ι → ℝ) (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    0 ≤ (euclideanKernel ι κ G V t x y).re := by
  change 0 ≤ gaussianDensity ι κ t x y *
    ∫ noise, pathWeight G V t (bridgePoint ι κ t x y noise) ∂bridgeNoiseLaw ι
  exact mul_nonneg (HFKA.gaussianDensity_nonneg ι κ hκ t x y)
    (integral_nonneg fun noise => HFKA.pathWeight_nonneg G V t _)

theorem flatPotential_measurable (j : ℕ) (W : Point → ℝ) (hW : boundedField W) :
    Measurable (flatPotential j W) :=
  ((THW005.particleSum_measurable hW.1).comp
    (DEDUP01.configAmbient j).symm.continuous.measurable).neg

theorem flatPotential_bound (j : ℕ) (W : Point → ℝ) (hW : boundedField W) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Z, |flatPotential j W Z| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := hW.2
  refine ⟨(j : ℝ) * M, mul_nonneg (Nat.cast_nonneg j) hM0, fun Z => ?_⟩
  have hb := THW005.particleSum_bounds hM ((DEDUP01.configAmbient j).symm Z)
  simpa only [flatPotential, abs_neg, abs_of_nonneg hb.1] using hb.2

theorem rawKernel_measurable (U : Set SFLean.Full.Challenge.V2.Stiffness.Paths.R3)
    (hU : IsOpen U) (r : ℝ) (j : ℕ) (W : Point → ℝ) (hW : boundedField W) (t : ℝ) :
    Measurable (Function.uncurry (rawKernel U r j W t)) := by
  change Measurable (fun z : Config j × Config j => rawKernel U r j W t z.1 z.2)
  by_cases ht : 0 < t
  · obtain ⟨M, _, hM⟩ := flatPotential_bound j W hW
    have h := measurable_euclideanKernel_real (Direction j) (fun _ => 1)
      (Operators.containerAllowed j U r) ((Operators.containerGeometry j U r hU).1)
      (flatPotential j W) (flatPotential_measurable j W hW) M hM ⟨t, ht⟩
    have hp : Measurable (fun z : Config j × Config j =>
        (DEDUP01.configAmbient j z.1, DEDUP01.configAmbient j z.2)) :=
      ((DEDUP01.configAmbient j).continuous.measurable.comp measurable_fst).prodMk
        ((DEDUP01.configAmbient j).continuous.measurable.comp measurable_snd)
    simp only [rawKernel, dite_eq_left ht]
    convert h.comp hp using 1
    rfl
  · simp only [rawKernel, dite_eq_right ht]
    exact measurable_const

theorem rawKernel_nonneg (U : Set SFLean.Full.Challenge.V2.Stiffness.Paths.R3)
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ) (X Y : Config j) :
    0 ≤ rawKernel U r j W t X Y := by
  unfold rawKernel
  split
  · exact euclideanKernel_real_nonneg _ _ (fun _ => zero_lt_one) _ _ _ _ _
  · exact le_rfl

theorem containerHeat_vacuum (U : Set SFLean.Full.Challenge.V2.Stiffness.Paths.R3)
    (r : ℝ) (W : Point → ℝ) (t : ℝ) (X Y : Config 0) :
    (containerHeat U).labelled r 0 W t X Y = 1 := by
  simp [containerHeat]

theorem containerHeat_empty (U : Set SFLean.Full.Challenge.V2.Stiffness.Paths.R3)
    (r : ℝ) (j : ℕ) (hj : 0 < j)
    (hn : ¬ ∃ u ∈ formDomain (.container (Contrib.CCAL.pointEquiv ⁻¹' U)) r j univ false,
      ‖u.1‖ = 1) (W : Point → ℝ) (t : ℝ) (X Y : Config j) :
    (containerHeat U).labelled r j W t X Y = 0 := by
  simp only [containerHeat, ite_eq_right (Nat.ne_of_gt hj), ite_eq_right hn]

theorem containerHeat_positive (U : Set SFLean.Full.Challenge.V2.Stiffness.Paths.R3)
    (hU : IsOpen U) :
    KernelPositivityStatement (.container (Contrib.CCAL.pointEquiv ⁻¹' U)) (containerHeat U) := by
  intro r j W t _hr hW _ht
  by_cases h0 : j = 0
  · simp only [containerHeat, h0, ite_eq_left]
    exact ⟨measurable_const, fun _ _ => zero_le_one⟩
  · by_cases hn : ∃ u ∈ formDomain (.container (Contrib.CCAL.pointEquiv ⁻¹' U)) r j univ false,
        ‖u.1‖ = 1
    · simpa only [containerHeat, ite_eq_right h0, ite_eq_left hn] using
        And.intro (rawKernel_measurable U hU r j W hW t) (rawKernel_nonneg U r j W t)
    · simp only [containerHeat, ite_eq_right h0, ite_eq_right hn]
      exact ⟨measurable_const, fun _ _ => le_rfl⟩

end SFLean.Full.W.CCAL67
