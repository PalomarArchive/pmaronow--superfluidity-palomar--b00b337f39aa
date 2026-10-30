module

public import SFLean.Full.Contrib.CCAL.Global
public import SFLean.W.THW046.NearCount
public import SFLean.W.THW020.Multiplication

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CFIX
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL

theorem measurable_gridIndex (l : ℝ) : Measurable (gridIndex l) := by
  apply Measurable.of_eval
  intro c
  exact ((measurable_pi_apply c : Measurable (fun x : Point => x c)).div_const l).floor

theorem measurable_denseCount {j : ℕ} (U : Set Point) (l : ℝ) :
    Measurable (denseCount (j := j) U l) := by
  have h (i : Fin j) : MeasurableSet {X : Config j |
      gridIndex l (X i) ∈ denseCells U l} :=
    ((Set.to_countable (denseCells U l)).measurableSet).preimage
      ((measurable_gridIndex l).comp (measurable_pi_apply i))
  change Measurable (fun X : Config j => denseCount U l X)
  simpa only [denseCount, Finset.card_eq_sum_ones, Finset.sum_filter] using
    Finset.measurable_sum (s := Finset.univ) (fun i _ =>
      Measurable.ite (h i) (measurable_const (a := (1 : ℕ))) measurable_const)

theorem denseCount_le {j : ℕ} (U : Set Point) (l : ℝ) (X : Config j) :
    denseCount U l X ≤ j := by
  simpa only [denseCount, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (s := (Finset.univ : Finset (Fin j)))
      (p := fun i => gridIndex l (X i) ∈ denseCells U l)

theorem denseCount_integrable {g : Geometry} {j : ℕ}
    (U : Set Point) (l : ℝ) (u : Jet g j) :
    Integrable (fun X => (denseCount U l X : ℝ) * ‖u.1 X‖^2) (configLaw g j) := by
  apply SFLean.Full.W.THW046.scalar_bounded_weight_integrable u.1
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_denseCount U l)) (B := j)
  intro X
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  change (denseCount U l X : ℝ) ≤ (j : ℝ)
  exact Nat.cast_le.mpr (denseCount_le U l X)

theorem denseExpect_bounds {g : Geometry} {j : ℕ}
    (U : Set Point) (l : ℝ) (u : Jet g j) :
    0 ≤ vectorExpect u (fun X => (denseCount U l X : ℝ)) ∧
      vectorExpect u (fun X => (denseCount U l X : ℝ)) ≤ (j : ℝ)*‖u.1‖^2 := by
  refine ⟨integral_nonneg (fun X => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)), ?_⟩
  calc
    _ ≤ ∫ X, (j : ℝ)*‖u.1 X‖^2 ∂configLaw g j :=
      integral_mono (denseCount_integrable U l u)
        (((Lp.memLp u.1).integrable_norm_pow (by norm_num)).const_mul (j : ℝ))
        (fun X => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (denseCount_le U l X))
          (sq_nonneg _))
    _ = _ := by rw [integral_const_mul, ← OAI.IndicatorStrong.norm_sq_integral]

theorem continuous_weighted_square {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (w : A → ℝ) (hw : Measurable w) (B : ℝ)
    (hB : ∀ x, |w x| ≤ B) :
    Continuous (fun u : Lp ℂ 2 μ => ∫ x, w x * ‖u x‖^2 ∂μ) := by
  let M := SFLean.Full.W.THW020.boundedMultiplier μ w hw B hB
  have he (u : Lp ℂ 2 μ) :
      inner ℂ u (M u) = ((∫ x, w x * ‖u x‖^2 ∂μ : ℝ) : ℂ) := by
    rw [SFLean.Full.W.THW020.boundedMultiplier_inner]
    convert (integral_complex_ofReal (μ := μ) (f := fun x => w x * ‖u x‖^2)) using 1
    congr 1
    ext x
    rw [inner_self_eq_norm_sq_to_K]
    change (w x : ℂ) * (‖u x‖ : ℂ)^2 = ((w x * ‖u x‖^2 : ℝ) : ℂ)
    push_cast
    rfl
  have hr (u : Lp ℂ 2 μ) :
      (∫ x, w x * ‖u x‖^2 ∂μ) = Complex.re (inner ℂ u (M u)) := by
    rw [he]
    rfl
  simp_rw [hr]
  exact Complex.continuous_re.comp (continuous_id.inner M.continuous)

theorem continuous_denseExpect (g : Geometry) (j : ℕ) (U : Set Point) (l : ℝ) :
    Continuous (fun u : Jet g j => vectorExpect u (fun X => (denseCount U l X : ℝ))) := by
  have hm : Measurable (fun X : Config j => (denseCount U l X : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_denseCount U l)
  have hb : ∀ X : Config j, |(denseCount U l X : ℝ)| ≤ (j : ℝ) := by
    intro X
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (denseCount_le U l X)
  exact (continuous_weighted_square (configLaw g j) _ hm (j : ℝ) hb).comp continuous_fst

end SFLean.Full.W.CFIX
