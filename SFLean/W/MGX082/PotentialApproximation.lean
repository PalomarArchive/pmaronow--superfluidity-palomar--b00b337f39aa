module

public import SFLean.Full.Magnetic.PotentialNodes
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-! Continuous approximations preserving the scalar-potential bound. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace SFLean.Full.W.MGX082

/-- The named torus law has finite mass. -/
theorem torusLaw_finite (N : ℕ) (L : SFLean.Full.Operators.Length) :
    IsFiniteMeasure (SFLean.Full.Operators.torusLaw N L) := by
  have : IsFiniteMeasureOnCompacts SFLean.Full.Operators.realLebesgue := by
    unfold SFLean.Full.Operators.realLebesgue
    infer_instance
  have : IsFiniteMeasure (SFLean.Full.Operators.realLebesgue.restrict (Ico 0 L.val)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono Ico_subset_Icc_self).trans_lt
        (isCompact_Icc.measure_lt_top (μ := SFLean.Full.Operators.realLebesgue))).ne
  have : IsFiniteMeasure (SFLean.Full.Operators.circleLaw L) := by
    unfold SFLean.Full.Operators.circleLaw
    infer_instance
  unfold SFLean.Full.Operators.torusLaw
  infer_instance

/-- Continuous approximation with the same pointwise bound and almost-everywhere convergence. -/
theorem exists_continuous_bounded_ae {α : Type*} [TopologicalSpace α] [NormalSpace α]
    [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    [μ.WeaklyRegular] (f : α → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hfB : ∀ x, |f x| ≤ B) :
    ∃ V : ℕ → α → ℝ,
      (∀ n, Continuous (V n) ∧ ∀ x, |V n x| ≤ B) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => V n x) atTop (𝓝 (f x)) := by
  have hmem : MemLp f 1 μ := MemLp.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hfB x)
  have happ (n : ℕ) : ∃ g : α →ᵇ ℝ,
      eLpNorm (f - (g : α → ℝ)) 1 μ ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    obtain ⟨g, hg, _⟩ := hmem.exists_boundedContinuous_eLpNorm_sub_le
      ENNReal.one_ne_top (by simp : (2 : ℝ≥0∞)⁻¹ ^ n ≠ 0)
    exact ⟨g, hg⟩
  choose g hg using happ
  have hlim : Tendsto (fun n => eLpNorm ((g n : α → ℝ) - f) 1 μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)) (fun _ => zero_le)
    intro n
    simpa only [eLpNorm_sub_comm] using hg n
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (1 : ℝ≥0∞) ≠ 0) hlim).exists_seq_tendsto_ae
  let clip : ℝ → ℝ := fun y => max (-B) (min B y)
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hclipB (y : ℝ) : |clip y| ≤ B := by
    exact abs_le.mpr ⟨le_max_left _ _,
      max_le (by linarith) (min_le_left _ _)⟩
  have hclipf (x : α) : clip (f x) = f x := by
    dsimp only [clip]
    rw [min_eq_right (abs_le.mp (hfB x)).2, max_eq_right (abs_le.mp (hfB x)).1]
  refine ⟨fun n x => clip (g (ns n) x), ?_, ?_⟩
  · intro n
    exact ⟨hclip.comp (g (ns n)).continuous, fun x => hclipB _⟩
  · filter_upwards [hns] with x hx
    simpa only [Function.comp_def, hclipf x] using (hclip.continuousAt.tendsto.comp hx)

/-- The original potential bound is preserved, and every approximating problem is regular. -/
theorem N15PotentialApproximationStatement_holds :
    SFLean.Full.Magnetic.N15PotentialApproximationStatement := by
  intro p hp
  have : Fact (0 < p.M.val) := ⟨p.M.property⟩
  have : BorelSpace (AddCircle p.M.val) := by
    change BorelSpace (ℝ ⧸ AddSubgroup.zmultiples p.M.val)
    infer_instance
  have : IsFiniteMeasure (SFLean.Full.Operators.torusLaw p.N p.M) :=
    torusLaw_finite p.N p.M
  obtain ⟨V, hV, hlim⟩ := exists_continuous_bounded_ae
    (SFLean.Full.Operators.torusLaw p.N p.M) p.potential hp.2.2.2.1
    p.bound hp.2.2.2.2.1 hp.2.2.2.2.2.1
  refine ⟨V, ⟨hV, hlim⟩, ?_⟩
  intro n
  refine ⟨?_, (hV n).1⟩
  exact ⟨hp.1, hp.2.1, hp.2.2.1, (hV n).1.measurable,
    hp.2.2.2.2.1, (hV n).2, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩

end SFLean.Full.W.MGX082
