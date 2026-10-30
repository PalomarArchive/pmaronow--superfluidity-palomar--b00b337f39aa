module

public import SFLean.Full.Normal.WeakFoundationNodes
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace SFLean.Full.W.NIX029

open SFLean.Full.Operators SFLean.Full.Normal

theorem realLebesgue_eq : realLebesgue = (MeasureSpace.volume : Measure ℝ) := rfl

theorem circleLaw_eq (L : Length) [Fact (0 < L.val)] :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  unfold circleLaw
  rw [realLebesgue_eq, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq (n : ℕ) (L : Length) [Fact (0 < L.val)] :
    torusLaw n L = (MeasureSpace.volume : Measure (Configuration n L)) := by
  simp only [torusLaw, circleLaw_eq]
  rfl

theorem coordinateShift_add (n : ℕ) (L : Length) (Z : Configuration n L)
    (p : Direction n) (t : ℝ) :
    coordinateShift n L Z p t = Z + coordinateShift n L 0 p t := by
  ext i c
  by_cases hi : i = p.1 <;> by_cases hc : c = p.2 <;>
    simp [coordinateShift, hi, hc]

theorem coordinateShift_comp (n : ℕ) (L : Length) (Z : Configuration n L)
    (p : Direction n) (s t : ℝ) :
    coordinateShift n L (coordinateShift n L Z p s) p t =
      coordinateShift n L Z p (s + t) := by
  ext i c
  by_cases hi : i = p.1 <;> by_cases hc : c = p.2 <;>
    simp [coordinateShift, hi, hc, add_assoc]

theorem continuous_coordinateShift (n : ℕ) (L : Length) (p : Direction n) :
    Continuous (fun q : Configuration n L × ℝ => coordinateShift n L q.1 p q.2) := by
  unfold coordinateShift
  fun_prop

theorem lipschitz_coordinateShift (n : ℕ) (L : Length) (Z : Configuration n L)
    (p : Direction n) : LipschitzWith 1 (coordinateShift n L Z p) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  apply (dist_pi_le_iff dist_nonneg).2
  intro c
  by_cases hi : i = p.1
  · subst i
    by_cases hc : c = p.2
    · subst c
      simp only [coordinateShift, Function.update_self, dist_add_left]
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, dist_eq_norm]
      exact QuotientAddGroup.norm_mk_le_norm
    · simp [coordinateShift, hc]
  · simp [coordinateShift, hi]

theorem measurable_sliceDerivative (n : ℕ) (L : Length) (f : Configuration n L → ℂ)
    (hf : Continuous f) (p : Direction n) : Measurable (sliceDerivative n L f p) := by
  have hc : Continuous (fun q : Configuration n L × ℝ =>
      f (coordinateShift n L q.1 p q.2)) :=
    hf.comp (continuous_coordinateShift n L p)
  change Measurable (fun Z => deriv (fun t => f (coordinateShift n L Z p t)) 0)
  exact (measurable_deriv_with_param
    (f := fun Z t => f (coordinateShift n L Z p t)) hc).comp measurable_prodMk_right

theorem lipschitz_coordinateSlice (n : ℕ) (L : Length) (f : Configuration n L → ℂ)
    (K : ℝ≥0) (hf : LipschitzWith K f) (Z : Configuration n L) (p : Direction n) :
    LipschitzWith K (fun t => f (coordinateShift n L Z p t)) := by
  simpa only [mul_one, Function.comp_def] using hf.comp (lipschitz_coordinateShift n L Z p)

theorem norm_sliceDerivative_le (n : ℕ) (L : Length) (f : Configuration n L → ℂ)
    (K : ℝ≥0) (hf : LipschitzWith K f) (p : Direction n) (Z : Configuration n L) :
    ‖sliceDerivative n L f p Z‖ ≤ K :=
  norm_deriv_le_of_lipschitz (lipschitz_coordinateSlice n L f K hf Z p)

theorem ae_coordinate_differentiable (n : ℕ) (L : Length) (f : Configuration n L → ℂ)
    (K : ℝ≥0) (hf : LipschitzWith K f) (p : Direction n) :
    ∀ᵐ Z ∂torusLaw n L,
      DifferentiableAt ℝ (fun t => f (coordinateShift n L Z p t)) 0 := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  let : IsFiniteMeasure (torusLaw n L) := by rw [torusLaw_eq]; infer_instance
  have hc : Continuous (fun q : Configuration n L × ℝ =>
      f (coordinateShift n L q.1 p q.2)) :=
    hf.continuous.comp (continuous_coordinateShift n L p)
  have hm : MeasurableSet {q : Configuration n L × ℝ |
      DifferentiableAt ℝ (fun t => f (coordinateShift n L q.1 p t)) q.2} :=
    measurableSet_of_differentiableAt_with_param ℝ
      (f := fun Z t => f (coordinateShift n L Z p t)) hc
  have ha : ∀ᵐ Z ∂torusLaw n L, ∀ᵐ s ∂(MeasureSpace.volume : Measure ℝ),
      DifferentiableAt ℝ (fun t => f (coordinateShift n L Z p t)) s :=
    Eventually.of_forall fun Z =>
      (lipschitz_coordinateSlice n L f K hf Z p).ae_differentiableAt_real
  obtain ⟨s, hs⟩ := ((Measure.ae_ae_comm hm).1 ha).exists
  have hz : ∀ᵐ Z ∂torusLaw n L,
      DifferentiableAt ℝ (fun t => f (coordinateShift n L
        (coordinateShift n L Z p s) p t)) 0 := by
    filter_upwards [hs] with Z hZ
    have hZ' : DifferentiableAt ℝ (fun t => f (coordinateShift n L Z p t)) (s + 0) := by
      simpa only [add_zero] using hZ
    have ht : DifferentiableAt ℝ (fun t : ℝ => s + t) 0 :=
      differentiableAt_id.const_add s
    simpa only [Function.comp_def, coordinateShift_comp] using hZ'.comp 0 ht
  rw [torusLaw_eq] at hz ⊢
  apply (eventually_add_left_iff
    (MeasureSpace.volume : Measure (Configuration n L)) (coordinateShift n L 0 p s)).1
  filter_upwards [hz] with Z hZ
  rwa [coordinateShift_add n L Z p s,
    add_comm Z (coordinateShift n L 0 p s)] at hZ

theorem CoordinateSliceStatement_holds : SFLean.Full.Normal.CoordinateSliceStatement := by
  intro n L f K hf p
  refine ⟨measurable_sliceDerivative n L f hf.continuous p, ?_⟩
  filter_upwards [ae_coordinate_differentiable n L f K hf p] with Z hZ
  exact ⟨hZ.hasDerivAt, norm_sliceDerivative_le n L f K hf p Z⟩

end SFLean.Full.W.NIX029
