module

public import SFLean.Full.Thermal.Energy.Insertion
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace SFLean.Full.W.THW038

open SFLean.Full.Thermal.Energy

abbrev orbitalLaw : Measure Point :=
  Measure.pi (fun _ : Fin 3 => (stdOrthonormalBasis ℝ ℝ).toBasis.addHaar)

theorem compact_cutoff (Ω C : Set Point) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∃ f : Point → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ ∀ x ∈ C, f x = 1 := by
  obtain ⟨V, hVo, hCV, hVΩ⟩ := hC.exists_isOpen_closure_subset
    (ho.mem_nhdsSet.2 hCΩ)
  obtain ⟨f, hf, hfr, hfs, hfC⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hVo hC.isClosed hCV
  have hsupport : tsupport f ⊆ Ω := by
    simpa only [tsupport, hfs] using hVΩ
  have hcompact : HasCompactSupport f :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport f) (hb.subset hsupport)
  exact ⟨f, hf, hcompact, hsupport, fun x => hfr (mem_range_self x),
    fun x hx => (hfC x).1 hx⟩

theorem square_integrable (μ : Measure Point) [IsFiniteMeasureOnCompacts μ]
    {f : Point → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) μ := by
  have h : Integrable (fun x => f x * f x) μ :=
    (hf.mul hf).integrable_of_hasCompactSupport hc.mul_right
  simpa only [pow_two] using h

theorem compact_mass_le (μ : Measure Point) [IsFiniteMeasureOnCompacts μ]
    {C : Set Point} (hC : IsCompact C) {f : Point → ℝ}
    (hi : Integrable (fun x => f x ^ 2) μ) (hfC : ∀ x ∈ C, f x = 1) :
    (μ C).toReal ≤ ∫ x, f x ^ 2 ∂μ := by
  change μ.real C ≤ _
  rw [← integral_indicator_one (μ := μ) hC.measurableSet]
  apply integral_mono
    ((integrableOn_const hC.measure_lt_top.ne).integrable_indicator hC.measurableSet) hi
  intro x
  by_cases hx : x ∈ C
  · simp only [indicator_of_mem hx, hfC x hx, one_pow]
    exact le_rfl
  · simp only [indicator_of_notMem hx]
    exact sq_nonneg _

theorem cutoff_exists (μ : Measure Point) [μ.IsAddHaarMeasure] (Ω : Set Point)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ f : Point → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (μ Ω).toReal / 2 ≤ ∫ x, f x ^ 2 ∂μ ∧
      0 < ∫ x, f x ^ 2 ∂μ := by
  have hfin : μ Ω ≠ ⊤ := hb.measure_lt_top.ne
  have hpos : 0 < (μ Ω).toReal :=
    ENNReal.toReal_pos (ho.measure_pos μ hne).ne' hfin
  obtain ⟨C, hCΩ, hC, hCm⟩ := ho.exists_lt_isCompact
    ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin).2 (half_lt_self hpos))
  obtain ⟨f, hf, hc, hs, hfr, hfC⟩ := compact_cutoff Ω C ho hb hC hCΩ
  have hlt : (μ Ω).toReal / 2 < (μ C).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hC.measure_lt_top.ne).1 hCm
  have hmass : (μ Ω).toReal / 2 ≤ ∫ x, f x ^ 2 ∂μ :=
    hlt.le.trans (compact_mass_le μ hC (square_integrable μ hf.continuous hc) hfC)
  exact ⟨f, hf, hc, hs, hfr, hmass, lt_of_lt_of_le (half_pos hpos) hmass⟩

def gradientSquare (f : Point → ℝ) (x : Point) : ℝ :=
  ∑ c : Fin 3, ‖fderiv ℝ f x (Pi.single c 1)‖ ^ 2

theorem gradientSquare_continuous {f : Point → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (gradientSquare f) := by
  apply continuous_finsetSum
  intro c hc
  exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2

theorem gradientSquare_compact {f : Point → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (gradientSquare f) := by
  have h : ∀ c : Fin 3, HasCompactSupport
      (fun x : Point => ‖fderiv ℝ f x (Pi.single c 1)‖ ^ 2) := by
    intro c
    exact (hf.fderiv_apply ℝ (Pi.single c 1)).comp_left
      (g := fun t : ℝ => ‖t‖ ^ 2) (by simp)
  convert HasCompactSupport.finset_sum (s := Finset.univ)
    (f := fun c x => ‖fderiv ℝ f x (Pi.single c 1)‖ ^ 2) (fun c _ => h c) using 1
  ext x
  simp only [gradientSquare, Finset.sum_apply]

theorem gradientSquare_integrable (μ : Measure Point) [IsFiniteMeasureOnCompacts μ] {f : Point → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Integrable (gradientSquare f) μ :=
  (gradientSquare_continuous hf).integrable_of_hasCompactSupport (gradientSquare_compact hc)

theorem gradientSquare_const_mul {f : Point → ℝ} (hf : Differentiable ℝ f)
    (a : ℝ) (x : Point) :
    gradientSquare (fun y => a * f y) x = a ^ 2 * gradientSquare f x := by
  unfold gradientSquare
  rw [fderiv_const_mul (hf x) a, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  simp [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem gradientSquare_comp_smul {f : Point → ℝ} (hf : Differentiable ℝ f)
    (a : ℝ) (x : Point) :
    gradientSquare (fun y => f (a • y)) x = a ^ 2 * gradientSquare f (a • x) := by
  have hd := (hf (a • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul a)
  simp only [Function.comp_def] at hd
  unfold gradientSquare
  rw [hd.fderiv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  simp [mul_pow, Real.norm_eq_abs, sq_abs]

end SFLean.Full.W.THW038
