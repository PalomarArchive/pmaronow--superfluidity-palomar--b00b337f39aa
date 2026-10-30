module

public import SFLean.W.THX002.KernelPair
public import SFLean.W.THW007.Multiplier
public import SFLean.W.THW023.StateLaw

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL06

open SFLean.Full.Thermal.Energy

theorem spectralValid_of_valid {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) : spectralStateValid σ :=
  ⟨hσ.1, hσ.2.1, fun k hk => (hσ.2.2.1 k hk).2, hσ.2.2.2⟩

theorem statePair_diagonal_hasSum {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (u : Scalar g j) :
    HasSum (fun k => σ.weight k * ‖inner ℂ u (σ.vector k).1‖ ^ 2)
      (statePair σ u u).re := by
  rw [← THX002.stateOperator_pair hσ]
  exact THW009.weightedRank_diagonal_hasSum σ.weight (fun k => (σ.vector k).1)
    (THX002.stateOperator_summable hσ) u

theorem statePair_multiplier_trace {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) {I : Type*} (b : HilbertBasis I ℂ (Scalar g j))
    (q : Config j → ℝ) (hq : MemLp (fun X => (q X : ℂ)) ∞ (configLaw g j)) :
    (∑' i, ENNReal.ofReal (statePair σ
      (THW007.multiplier _ hq (b i)) (THW007.multiplier _ hq (b i))).re) =
      ∑' k, ENNReal.ofReal
        (σ.weight k * ‖THW007.multiplier _ hq (σ.vector k).1‖ ^ 2) := by
  let Q := THW007.multiplier _ hq
  have hsym := THW007.real_multiplier_symmetric q hq
  calc
    _ = ∑' i, ∑' k, ENNReal.ofReal
        (σ.weight k * ‖inner ℂ (Q (b i)) (σ.vector k).1‖ ^ 2) := by
      apply tsum_congr
      intro i
      rw [← (statePair_diagonal_hasSum hσ (Q (b i))).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hσ.1 k) (sq_nonneg _))
          (statePair_diagonal_hasSum hσ (Q (b i))).summable]
    _ = ∑' k, ∑' i, ENNReal.ofReal
        (σ.weight k * ‖inner ℂ (Q (b i)) (σ.vector k).1‖ ^ 2) := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      have hr := (OAI.HardSphere.Density.parseval b (Q (σ.vector k).1)).mul_left
        (σ.weight k)
      have hs := ENNReal.ofReal_tsum_of_nonneg
        (fun i => mul_nonneg (hσ.1 k) (sq_nonneg _)) hr.summable
      rw [hr.tsum_eq] at hs
      rw [hs]
      apply tsum_congr
      intro i
      exact congrArg (fun z : ℂ => ENNReal.ofReal (σ.weight k * ‖z‖ ^ 2))
        (hsym (b i) (σ.vector k).1)

theorem multiplier_weighted_mass {g : Geometry} {j : ℕ} (σ : State g j)
    (hw : ∀ k, 0 ≤ σ.weight k) (q : Config j → ℝ) (hqm : Measurable q)
    (hq : MemLp (fun X => (q X : ℂ)) ∞ (configLaw g j)) :
    ((positionLaw σ).withDensity (fun X => ENNReal.ofReal (q X ^ 2))) univ =
      ∑' k, ENNReal.ofReal
        (σ.weight k * ‖THW007.multiplier _ hq (σ.vector k).1‖ ^ 2) := by
  have hd : Measurable (fun X => ∑' k,
      ENNReal.ofReal (σ.weight k * ‖(σ.vector k).1 X‖ ^ 2)) :=
    Measurable.tsum (fun k => THW023.component_density_measurable σ k)
  rw [positionLaw, ← withDensity_mul _ hd (hqm.pow_const 2).ennreal_ofReal,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [Pi.mul_apply, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum]
  · apply tsum_congr
    intro k
    simp_rw [ENNReal.ofReal_mul (hw k), mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [← THW023.scalar_norm_sq_integral,
      ofReal_integral_eq_lintegral_ofReal
        ((Lp.memLp _).integrable_norm_pow (by decide))
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
    apply lintegral_congr_ae
    filter_upwards [THW007.multiplier_ae _ hq (σ.vector k).1] with X hX
    rw [hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  · intro k
    exact (THW023.component_density_measurable σ k).mul
      (hqm.pow_const 2).ennreal_ofReal |>.aemeasurable

theorem weighted_mass_indicator {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (q : α → ℝ) {s : Set α} (hs : MeasurableSet s) :
    (μ.withDensity (fun X => ENNReal.ofReal (s.indicator q X ^ 2))) univ =
      (μ.withDensity (fun X => ENNReal.ofReal (q X ^ 2))) s := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    withDensity_apply _ hs, ← lintegral_indicator hs]
  apply lintegral_congr
  intro X
  by_cases hX : X ∈ s <;> simp [hX]

theorem multiplier_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (q t : α → ℝ) (hq : MemLp (fun X => (q X : ℂ)) ∞ μ)
    (ht : MemLp (fun X => (t X : ℂ)) ∞ μ)
    (hqt : MemLp (fun X => ((q X * t X : ℝ) : ℂ)) ∞ μ) (u : Lp ℂ 2 μ) :
    THW007.multiplier _ hq (THW007.multiplier _ ht u) =
      THW007.multiplier _ hqt u := by
  apply Lp.ext
  filter_upwards [THW007.multiplier_ae _ hq (THW007.multiplier _ ht u),
    THW007.multiplier_ae _ ht u, THW007.multiplier_ae _ hqt u] with X h1 h2 h3
  rw [h1, h2, h3, Complex.ofReal_mul, mul_assoc]

theorem kernel_integrand_measurable {g : Geometry} {j : ℕ} (σ : State g j)
    (u v : Scalar g j) : Measurable (fun Z : Config j × Config j =>
      star (u Z.1) * stateKernel σ Z.1 Z.2 * v Z.2) :=
  ((continuous_star.measurable.comp
    ((Lp.stronglyMeasurable u).measurable.comp measurable_fst)).mul
    (THX002.stateKernel_measurable σ)).mul
      ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)

theorem statePair_of_kernel_multiplier {g : Geometry} {j : ℕ} {σ ρ : State g j}
    (hσ : spectralStateValid σ) (hρ : spectralStateValid ρ)
    (q : Config j → ℝ) (hq : MemLp (fun X => (q X : ℂ)) ∞ (configLaw g j))
    (he : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel σ X Y = (q X : ℂ) * stateKernel ρ X Y * (q Y : ℂ))
    (u v : Scalar g j) :
    statePair σ u v = statePair ρ
      (THW007.multiplier _ hq u) (THW007.multiplier _ hq v) := by
  have := THX002.configLaw_sigmaFinite g j
  rw [THX002.statePair_kernel_integral hσ, THX002.statePair_kernel_integral hρ]
  apply integral_congr_ae
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (kernel_integrand_measurable σ u v)
    (kernel_integrand_measurable ρ (THW007.multiplier _ hq u)
      (THW007.multiplier _ hq v)))).mpr
  filter_upwards [he, THW007.multiplier_ae _ hq u] with X hX hu
  filter_upwards [hX, THW007.multiplier_ae _ hq v] with Y hXY hv
  rw [hu, hv, hXY, star_mul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

theorem positionLaw_of_kernel_multiplier {g : Geometry} {j : ℕ} {σ ρ : State g j}
    (hσ : spectralStateValid σ) (hρ : spectralStateValid ρ)
    (q : Config j → ℝ) (hqm : Measurable q)
    (hq : MemLp (fun X => (q X : ℂ)) ∞ (configLaw g j))
    (he : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel σ X Y = (q X : ℂ) * stateKernel ρ X Y * (q Y : ℂ)) :
    positionLaw σ = (positionLaw ρ).withDensity
      (fun X => ENNReal.ofReal (q X ^ 2)) := by
  ext s hs
  let t : Config j → ℝ := s.indicator (fun _ => 1)
  have htm : Measurable t := measurable_const.indicator hs
  have ht : MemLp (fun X => (t X : ℂ)) ∞ (configLaw g j) := by
    convert (memLp_top_const (1 : ℂ) (μ := configLaw g j)).indicator hs using 1
    ext X
    by_cases hX : X ∈ s <;> simp [t, hX]
  have hqt : MemLp (fun X => ((q X * t X : ℝ) : ℂ)) ∞ (configLaw g j) := by
    convert hq.mul ht using 1
    · ext X
      exact Complex.ofReal_mul (q X) (t X)
    · infer_instance
  let b := OAI.HardSphere.Density.basis (Scalar g j)
  have ht_mass : ((positionLaw σ).withDensity
      (fun X => ENNReal.ofReal (t X ^ 2))) univ = positionLaw σ s := by
    have h := weighted_mass_indicator (positionLaw σ) (fun _ => 1) hs
    simp only [one_pow, ENNReal.ofReal_one] at h
    change ((positionLaw σ).withDensity
      (fun X => ENNReal.ofReal (t X ^ 2))) univ = ((positionLaw σ).withDensity 1) s at h
    simpa only [withDensity_one] using h
  have hqt_mass : ((positionLaw ρ).withDensity
      (fun X => ENNReal.ofReal ((q X * t X) ^ 2))) univ =
      ((positionLaw ρ).withDensity (fun X => ENNReal.ofReal (q X ^ 2))) s := by
    convert weighted_mass_indicator (positionLaw ρ) q hs using 2
    congr 1
    funext X
    by_cases hX : X ∈ s <;> simp [t, hX]
  rw [← ht_mass, ← hqt_mass, multiplier_weighted_mass σ hσ.1 t htm ht,
    multiplier_weighted_mass ρ hρ.1 (fun X => q X * t X) (hqm.mul htm) hqt,
    ← statePair_multiplier_trace hσ b t ht,
    ← statePair_multiplier_trace hρ b (fun X => q X * t X) hqt]
  apply tsum_congr
  intro i
  rw [statePair_of_kernel_multiplier hσ hρ q hq he,
    multiplier_comp q t hq ht hqt]

end SFLean.Full.W.ACAL06
