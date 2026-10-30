module

public import SFLean.W.RESID13.SpectralRows

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID13
open SFLean.Full.Thermal.Energy
open THW008

def marginalFeature {J n k : ℕ} {g : Geometry}
    (e : Config n × Config k ≃ᵐ Config J) (σ : State g J) (c : ℝ)
    (B : Config J → ℝ) (z : (ℕ × Config k) × Config n) : ℂ :=
  (B (e (z.2,z.1.2)) : ℂ) * spectralFeature σ c (z.1.1,e (z.2,z.1.2))

theorem featureMap_preserving {J n k : ℕ} {g : Geometry}
    (e : Config n × Config k ≃ᵐ Config J)
    (he : MeasurePreserving e ((configLaw g n).prod (configLaw g k)) (configLaw g J)) :
    MeasurePreserving (fun z : (ℕ × Config k) × Config n => (z.1.1,e (z.2,z.1.2)))
      ((Measure.count.prod (configLaw g k)).prod (configLaw g n))
      (Measure.count.prod (configLaw g J)) := by
  let := configLaw_sigmaFinite g n
  let := configLaw_sigmaFinite g k
  exact ((MeasurePreserving.id Measure.count).prod he).comp
    (((MeasurePreserving.id Measure.count).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc Measure.count (configLaw g k) (configLaw g n)))

theorem marginalFeature_measurable {J n k : ℕ} {g : Geometry}
    (e : Config n × Config k ≃ᵐ Config J) (σ : State g J) (c : ℝ)
    {B : Config J → ℝ} (hB : Measurable B) :
    StronglyMeasurable (marginalFeature e σ c B) := by
  have hm : Measurable (fun z : (ℕ × Config k) × Config n => e (z.2,z.1.2)) :=
    e.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact ((Complex.continuous_ofReal.measurable.comp (hB.comp hm)).stronglyMeasurable).mul
    ((spectralFeature_measurable σ c).comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk hm))

theorem marginalFeature_memLp {J n k : ℕ} {g : Geometry}
    (e : Config n × Config k ≃ᵐ Config J)
    (he : MeasurePreserving e ((configLaw g n).prod (configLaw g k)) (configLaw g J))
    {σ : State g J} (hσ : spectralStateValid σ) {c : ℝ} (hc : 0 ≤ c)
    {B : Config J → ℝ} (hB : Measurable B) (hb : ∃ M : ℝ, ∀ X, |B X| ≤ M) :
    MemLp (marginalFeature e σ c B) 2
      ((Measure.count.prod (configLaw g k)).prod (configLaw g n)) := by
  obtain ⟨M,hM⟩ := hb
  have hm := featureMap_preserving e he
  have hf := (spectralFeature_memLp hσ hc).comp_measurePreserving hm
  have hBm : Measurable (fun z : (ℕ × Config k) × Config n =>
      (B (e (z.2,z.1.2)) : ℂ)) := by
    fun_prop
  have hBt : MemLp (fun z : (ℕ × Config k) × Config n => (B (e (z.2,z.1.2)) : ℂ)) ∞
      ((Measure.count.prod (configLaw g k)).prod (configLaw g n)) := by
    apply memLp_top_of_bound hBm.aestronglyMeasurable M
    filter_upwards [] with z
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hM (e (z.2,z.1.2))
  exact hBt.mul hf

theorem marginalFeature_pair {J n k : ℕ} {g : Geometry}
    (e : Config n × Config k ≃ᵐ Config J) {σ : State g J}
    (hw : ∀ m, 0 ≤ σ.weight m) {c : ℝ} (hc : 0 ≤ c)
    (B : Config J → ℝ) (m : ℕ) (Z : Config k) (X Y : Config n) :
    inner ℂ (marginalFeature e σ c B ((m,Z),Y))
      (marginalFeature e σ c B ((m,Z),X)) =
      (c : ℂ) * (B (e (X,Z)) : ℂ) *
        ((σ.weight m : ℂ) * (σ.vector m).1 (e (X,Z)) *
          star ((σ.vector m).1 (e (Y,Z)))) * (B (e (Y,Z)) : ℂ) := by
  change inner ℂ ((B (e (Y,Z)) : ℂ) • spectralFeature σ c (m,e (Y,Z)))
    ((B (e (X,Z)) : ℂ) • spectralFeature σ c (m,e (X,Z))) = _
  rw [inner_smul_left, inner_smul_right]
  rw [spectralFeature_pair hw hc]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

theorem marginalFeature_pair_tsum {J n k : ℕ} {g : Geometry}
    (e : Config n × Config k ≃ᵐ Config J) {σ : State g J}
    (hw : ∀ m, 0 ≤ σ.weight m) {c : ℝ} (hc : 0 ≤ c)
    (B : Config J → ℝ) (Z : Config k) (X Y : Config n) :
    (∑' m, inner ℂ (marginalFeature e σ c B ((m,Z),Y))
      (marginalFeature e σ c B ((m,Z),X))) =
      (c : ℂ) * (B (e (X,Z)) : ℂ) * stateKernel σ (e (X,Z)) (e (Y,Z)) *
        (B (e (Y,Z)) : ℂ) := by
  simp_rw [marginalFeature_pair e hw hc]
  rw [stateKernel, tsum_mul_right, tsum_mul_left]

theorem marginalRow_inner {J n k : ℕ} {g : Geometry}
    (e : Config n × Config k ≃ᵐ Config J) {σ : State g J}
    (hw : ∀ m, 0 ≤ σ.weight m) {c : ℝ} (hc : 0 ≤ c)
    (B : Config J → ℝ) {X Y : Config n}
    (hX : MemLp (fun z => marginalFeature e σ c B (z,X)) 2
      (Measure.count.prod (configLaw g k)))
    (hY : MemLp (fun z => marginalFeature e σ c B (z,Y)) 2
      (Measure.count.prod (configLaw g k))) :
    inner ℂ (sliceL2 (Measure.count.prod (configLaw g k)) (marginalFeature e σ c B) Y)
      (sliceL2 (Measure.count.prod (configLaw g k)) (marginalFeature e σ c B) X) =
      ∫ Z, (c : ℂ) * (B (e (X,Z)) : ℂ) * stateKernel σ (e (X,Z)) (e (Y,Z)) *
        (B (e (Y,Z)) : ℂ) ∂configLaw g k := by
  let := configLaw_sigmaFinite g k
  have hi := row_pair_integrable (Measure.count.prod (configLaw g k)) _ hX hY
  rw [row_inner _ _ hX hY, integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with Z hZ
  rw [integral_countable hZ]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  exact marginalFeature_pair_tsum e hw hc B Z X Y

theorem marginalFeature_norm_sq {J n k : ℕ} {g : Geometry}
    (e : Config n × Config k ≃ᵐ Config J) {σ : State g J}
    (hw : ∀ m, 0 ≤ σ.weight m) {c : ℝ} (hc : 0 ≤ c)
    (B : Config J → ℝ) (z : (ℕ × Config k) × Config n) :
    ‖marginalFeature e σ c B z‖ ^ 2 = c * B (e (z.2,z.1.2)) ^ 2 *
      (σ.weight z.1.1 * ‖(σ.vector z.1.1).1 (e (z.2,z.1.2))‖ ^ 2) := by
  rw [marginalFeature, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    spectralFeature_norm_sq hw hc]
  ring

theorem marginalRow_density {J n k : ℕ} {g : Geometry}
    (e : Config n × Config k ≃ᵐ Config J) {σ : State g J}
    (hw : ∀ m, 0 ≤ σ.weight m) {c : ℝ} (hc : 0 ≤ c)
    {B : Config J → ℝ} (hB : Measurable B) {X : Config n}
    (hX : MemLp (fun z => marginalFeature e σ c B (z,X)) 2
      (Measure.count.prod (configLaw g k))) :
    ENNReal.ofReal (‖sliceL2 (Measure.count.prod (configLaw g k))
      (marginalFeature e σ c B) X‖ ^ 2) =
      ∫⁻ Z, ENNReal.ofReal (c * B (e (X,Z)) ^ 2) *
        ∑' m, ENNReal.ofReal (σ.weight m * ‖(σ.vector m).1 (e (X,Z))‖ ^ 2)
        ∂configLaw g k := by
  let := configLaw_sigmaFinite g k
  have he : sliceL2 (Measure.count.prod (configLaw g k)) (marginalFeature e σ c B) X =
      hX.toLp (fun z => marginalFeature e σ c B (z,X)) := by
    simp only [sliceL2, dite_eq_left hX]
  rw [he, ← Contrib.CC01.HalfTrace.integral_sq_norm _ hX]
  have hm : Measurable (fun z : ℕ × Config k =>
      ENNReal.ofReal (‖marginalFeature e σ c B (z,X)‖ ^ 2)) :=
    (((marginalFeature_measurable e σ c hB).comp_measurable
      (measurable_id.prodMk measurable_const)).norm.pow 2).measurable.ennreal_ofReal
  rw [lintegral_prod_symm _ hm.aemeasurable]
  apply lintegral_congr
  intro Z
  rw [lintegral_count]
  simp_rw [marginalFeature_norm_sq e hw hc B,
    ENNReal.ofReal_mul (mul_nonneg hc (sq_nonneg _))]
  exact ENNReal.tsum_mul_left

end SFLean.Full.W.RESID13
