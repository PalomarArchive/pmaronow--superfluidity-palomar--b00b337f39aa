module

public import SFLean.W.UFK27S.Geometry

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK27S

open Contrib.BHYP Contrib.HFKA Operators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Length}

theorem pathWeight_zero_mono {X : Type} {G H : Set X} (h : G ⊆ H)
    (t : Defs.Paths.Duration) (p : Defs.Paths.Time → X) :
    pathWeight G (fun _ => 0) t p ≤ pathWeight H (fun _ => 0) t p := by
  rw [HFKA.pathWeight_zero, HFKA.pathWeight_zero]
  by_cases hG : ∀ s, p s ∈ G
  · rw [ite_eq_left hG, ite_eq_left (fun s => h (hG s))]
  · rw [ite_eq_right hG]
    split <;> norm_num

theorem zeroBridgeExpectation_tendsto {G : Set (Periodic ι L)} (hG : IsOpen G)
    (κ : ι → ℝ) (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    Tendsto (fun n => ∫ noise, pathWeight (periodicInner G n) (fun _ => 0) t
      (HFKA.periodicBridgePath ι L κ t x y noise) ∂bridgeNoiseLaw ι) atTop
      (𝓝 (∫ noise, pathWeight G (fun _ => 0) t
        (HFKA.periodicBridgePath ι L κ t x y noise) ∂bridgeNoiseLaw ι)) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro n
    exact ((HFKA.measurable_pathWeight (periodicInner G n) (periodicInner_open G n)
      (fun _ => 0) measurable_const 0 (by intro _; simp) t).comp
        (HFKA.measurable_periodicBridgePath ι L κ t x y)).aestronglyMeasurable
  · exact integrable_const 1
  · intro n
    apply Eventually.of_forall
    intro noise
    rw [HFKA.pathWeight_zero]
    split <;> norm_num
  · apply Eventually.of_forall
    intro noise
    apply tendsto_const_nhds.congr'
    filter_upwards [pathWeight_inner_eventually hG t
      (HFKA.periodicBridgePath ι L κ t x y noise)] with n hn using hn.symm

theorem zeroBridgeExpectation_mono {G H : Set (Periodic ι L)}
    (hG : IsOpen G) (hH : IsOpen H) (hGH : G ⊆ H)
    (κ : ι → ℝ) (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    (∫ noise, pathWeight G (fun _ => 0) t
      (HFKA.periodicBridgePath ι L κ t x y noise) ∂bridgeNoiseLaw ι) ≤
    (∫ noise, pathWeight H (fun _ => 0) t
      (HFKA.periodicBridgePath ι L κ t x y noise) ∂bridgeNoiseLaw ι) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  apply integral_mono
    (HFKA.bridgeWeight_integrable (bridgeNoiseLaw ι) G hG (fun _ => 0)
      measurable_const 0 (by intro _; simp) t _
        (HFKA.measurable_periodicBridgePath ι L κ t x y))
    (HFKA.bridgeWeight_integrable (bridgeNoiseLaw ι) H hH (fun _ => 0)
      measurable_const 0 (by intro _; simp) t _
        (HFKA.measurable_periodicBridgePath ι L κ t x y))
  intro noise
  exact pathWeight_zero_mono hGH t _

theorem periodicMass_inner_tendsto {G : Set (Periodic ι L)} (hG : IsOpen G)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (x y : Periodic ι L) :
    Tendsto (fun n => periodicMass ι L κ (periodicInner G n) (fun _ => 0) t x y)
      atTop (𝓝 (periodicMass ι L κ G (fun _ => 0) t x y)) := by
  let X : Euclidean ι := WithLp.toLp 2 (periodicRepresentative ι L x)
  let Y (k : ι → ℤ) : Euclidean ι :=
    WithLp.toLp 2 (fun i => periodicRepresentative ι L y i + L.val * (k i : ℝ))
  let term (H : Set (Periodic ι L)) (k : ι → ℤ) : ℝ≥0∞ :=
    ENNReal.ofReal (gaussianDensity ι κ t X (Y k) *
      ∫ noise, pathWeight H (fun _ => 0) t
        (HFKA.periodicBridgePath ι L κ t X (Y k) noise) ∂bridgeNoiseLaw ι)
  have ht (k : ι → ℤ) : Tendsto (fun n => term (periodicInner G n) k) atTop
      (𝓝 (term G k)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((zeroBridgeExpectation_tendsto hG κ t X (Y k)).const_mul _)
  have hm (k : ι → ℤ) : Monotone (fun n => term (periodicInner G n) k) := by
    intro n m hnm
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (HFKA.gaussianDensity_nonneg ι κ hκ t X (Y k))
    exact zeroBridgeExpectation_mono (periodicInner_open G n) (periodicInner_open G m)
      (periodicInner_mono G hnm) κ t X (Y k)
  have hsum := lintegral_tendsto_of_tendsto_of_monotone
    (μ := Measure.count (α := ι → ℤ))
    (fun n => (measurable_of_countable (term (periodicInner G n))).aemeasurable)
    (Eventually.of_forall hm) (Eventually.of_forall ht)
  simpa only [lintegral_count, term, periodicMass, HFKA.periodicBridgePath,
    ContinuousMap.coe_mk, X, Y] using hsum

theorem periodicKernel_inner_tendsto {G : Set (Periodic ι L)} (hG : IsOpen G)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (x y : Periodic ι L) :
    Tendsto (fun n => periodicKernel ι L κ (periodicInner G n) (fun _ => 0) t x y)
      atTop (𝓝 (periodicKernel ι L κ G (fun _ => 0) t x y)) := by
  have hfin := HFKA.PeriodicMassFinitenessStatement_holds ι L κ hκ G hG
    (fun _ => 0) measurable_const 0 le_rfl (by intro _; simp) t x y
  simp_rw [HFKA06.periodicKernel_zero_eq ι L κ hκ _
    (periodicInner_open G _) t, HFKA06.periodicKernel_zero_eq ι L κ hκ G hG t]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((ENNReal.continuousAt_toReal hfin).tendsto.comp
      (periodicMass_inner_tendsto hG κ hκ t x y))

theorem kernelPair_inner_integral_tendsto {G : Set (Periodic ι L)} (hG : IsOpen G)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (f g : PeriodicL2 ι L) :
    Tendsto (fun n => ∫ z, kernelPair (periodicLaw ι L)
      (periodicKernel ι L κ (periodicInner G n) (fun _ => 0) t) f g z
        ∂((periodicLaw ι L).prod (periodicLaw ι L))) atTop
      (𝓝 (∫ z, kernelPair (periodicLaw ι L)
        (periodicKernel ι L κ G (fun _ => 0) t) f g z
          ∂((periodicLaw ι L).prod (periodicLaw ι L)))) := by
  let := HFKA06.periodicLaw_finite ι L
  obtain ⟨C, _, hb⟩ := HFKA06.periodicKernel_zero_uniform_bound ι L κ hκ t
  apply tendsto_integral_of_dominated_convergence
    (fun z : Periodic ι L × Periodic ι L => C * (‖g z.1‖ * ‖f z.2‖))
  · intro n
    exact (HFKA06.kernelPair_zero_integrable ι L κ hκ (periodicInner G n)
      (periodicInner_open G n) t f g).aestronglyMeasurable
  · exact (((Lp.memLp g).integrable (by norm_num)).norm.mul_prod
      ((Lp.memLp f).integrable (by norm_num)).norm).const_mul C
  · intro n
    apply Eventually.of_forall
    intro z
    rw [kernelPair, norm_mul, norm_mul, norm_star]
    calc
      _ ≤ ‖g z.1‖ * C * ‖f z.2‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb _ (periodicInner_open G n) z.1 z.2)
            (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  · apply Eventually.of_forall
    intro z
    exact ((periodicKernel_inner_tendsto hG κ hκ t z.1 z.2).const_mul _).mul_const _

end SFLean.Full.W.UFK27S
