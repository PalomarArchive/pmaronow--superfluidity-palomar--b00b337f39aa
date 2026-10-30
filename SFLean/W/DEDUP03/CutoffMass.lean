module

public import SFLean.Full.Contrib.DEDUP.Insertion
public import SFLean.W.ARM15.CutoffMass
public import SFLean.W.AFD35.Volume

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.DEDUP03
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW036

/-- The region in which one old label can reduce the insertion cutoff. -/
def cutoffBall (g : Geometry) (r : ℝ) (x : Point) : Set Point :=
  {y | distance g y x < 2*r}

theorem cutoffBall_measurable (g : Geometry) (r : ℝ) (x : Point) :
    MeasurableSet (cutoffBall g r x) :=
  measurableSet_lt ((continuous_distance g).comp
    (continuous_id.prodMk continuous_const)).measurable measurable_const

theorem cutoffBall_measure_le (g : Geometry) {r : ℝ} (hr : 0 < r) (x : Point) :
    pointLaw g (cutoffBall g r x) ≤ ENNReal.ofReal (64*r^3) := by
  calc
    _ ≤ ENNReal.ofReal ((2*(2*r))^3) :=
      SFLean.Full.W.AFD35.distance_ball_measure g x (2*r) (by positivity)
    _ = _ := by congr 1; ring

theorem cutoffBall_volume_le (g : Geometry) {r : ℝ} (hr : 0 < r) (x : Point) :
    (pointLaw g).real (cutoffBall g r x) ≤ 64*r^3 :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (cutoffBall_measure_le g hr x)

theorem cutoffBall_integrable (g : Geometry) {r : ℝ} (hr : 0 < r) (x : Point) :
    Integrable ((cutoffBall g r x).indicator (fun _ => (1 : ℝ))) (pointLaw g) := by
  have hfinite : pointLaw g (cutoffBall g r x) ≠ ⊤ :=
    ne_of_lt ((cutoffBall_measure_le g hr x).trans_lt ENNReal.ofReal_lt_top)
  exact (integrableOn_const hfinite).integrable_indicator (cutoffBall_measurable g r x)

def relevantLabels {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (X : Config j) : Finset (Fin j) := by
  classical
  exact Finset.univ.filter (fun i =>
    ∃ y ∈ tsupport w.value, distance g (X i) y ≤ 2*r)

theorem relevantLabels_card {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (X : Config j) : (relevantLabels g r w X).card = localOccupancy g r w X := rfl

theorem mem_relevantLabels {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (X : Config j) (y : Point) (hy : w.value y ≠ 0) (i : Fin j)
    (hi : y ∈ cutoffBall g r (X i)) : i ∈ relevantLabels g r w X := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, y, subset_tsupport w.value hy, ?_⟩
  rw [SFLean.Full.W.ARM15.distance_symm]
  exact le_of_lt hi

/-- The loss is supported on balls belonging to labels near the orbital support. -/
theorem mass_loss_pointwise {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (w : Orbital) (hw : orbitalValid g w) (X : Config j) (y : Point) :
    w.value y ^ 2 ≤ rawOrbital g r w X y ^ 2 +
      w.bound * ∑ i ∈ relevantLabels g r w X,
        (cutoffBall g r (X i)).indicator (fun _ => (1 : ℝ)) y := by
  classical
  have hind (i : Fin j) :
      0 ≤ (cutoffBall g r (X i)).indicator (fun _ => (1 : ℝ)) y :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hsum : 0 ≤ ∑ i ∈ relevantLabels g r w X,
      (cutoffBall g r (X i)).indicator (fun _ => (1 : ℝ)) y :=
    Finset.sum_nonneg (fun i _ => hind i)
  have hb : 0 ≤ w.bound := hw.2.2.2.2.1
  by_cases hnear : ∃ i ∈ relevantLabels g r w X, y ∈ cutoffBall g r (X i)
  · obtain ⟨i, hi, hy⟩ := hnear
    have hs := Finset.single_le_sum (f := fun i =>
      (cutoffBall g r (X i)).indicator (fun _ => (1 : ℝ)) y)
      (fun i _ => hind i) hi
    rw [Set.indicator_of_mem hy] at hs
    have hmul := mul_le_mul_of_nonneg_left hs hb
    have hwB := hw.2.2.2.2.2.1 y
    nlinarith [sq_nonneg (rawOrbital g r w X y)]
  · by_cases hy : w.value y = 0
    · rw [hy, zero_pow (by decide : 2 ≠ 0)]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hb hsum)
    · have hfar : ∀ i, 2*r ≤ distance g y (X i) := by
        intro i
        by_contra hi
        have hi' : y ∈ cutoffBall g r (X i) := lt_of_not_ge hi
        exact hnear ⟨i, mem_relevantLabels g r w X y hy i hi', hi'⟩
      rw [rawOrbital_eq_mul_minimumCutoff,
        SFLean.Full.W.ARM15.minimumCutoff_eq_one_of_far g hr X y hfar, mul_one]
      exact le_add_of_nonneg_right (mul_nonneg hb hsum)

theorem cutoffBall_sum_integrable {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (X : Config j) (J : Finset (Fin j)) :
    Integrable (fun y => ∑ i ∈ J,
      (cutoffBall g r (X i)).indicator (fun _ => (1 : ℝ)) y) (pointLaw g) :=
  integrable_finsetSum J (fun i _ => cutoffBall_integrable g hr (X i))

theorem cutoffBall_sum_integral_le {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (X : Config j) (J : Finset (Fin j)) :
    (∫ y, ∑ i ∈ J, (cutoffBall g r (X i)).indicator (fun _ => (1 : ℝ)) y
      ∂pointLaw g) ≤ (J.card : ℝ)*(64*r^3) := by
  rw [integral_finsetSum _ (fun i _ => cutoffBall_integrable g hr (X i))]
  calc
    _ = ∑ i ∈ J, (pointLaw g).real (cutoffBall g r (X i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_indicator_one (cutoffBall_measurable g r (X i))
    _ ≤ ∑ _i ∈ J, 64*r^3 :=
      Finset.sum_le_sum (fun i _ => cutoffBall_volume_le g hr (X i))
    _ = _ := by simp

theorem fiberMass_lower {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (w : Orbital) (hw : orbitalValid g w) (X : Config j) :
    1 - 64*w.bound*(localOccupancy g r w X : ℝ)*r^3 ≤ fiberMass g r w X := by
  have hf := rawOrbital_sq_integrable g r w hw X
  have hi := cutoffBall_sum_integrable g hr X (relevantLabels g r w X)
  have h := integral_mono hw.2.2.1 (hf.add (hi.const_mul w.bound))
    (mass_loss_pointwise g hr w hw X)
  simp only [Pi.add_apply] at h
  rw [hw.2.2.2.1, integral_add hf (hi.const_mul w.bound), integral_const_mul] at h
  have hh := mul_le_mul_of_nonneg_left
    (cutoffBall_sum_integral_le g hr X (relevantLabels g r w X)) hw.2.2.2.2.1
  rw [relevantLabels_card] at hh
  unfold fiberMass
  nlinarith

theorem CutoffMassStatement_holds : SFLean.Full.Contrib.DEDUP.CutoffMassStatement := by
  refine ⟨64, by norm_num, ?_⟩
  intro g _ r w hr hw j k hs X hk
  refine ⟨rawOrbital_sq_integrable g r w hw X, ?_⟩
  have hz := fiberMass_lower g hr w hw X
  have hk' : (localOccupancy g r w X : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hb : 0 ≤ w.bound := hw.2.2.2.2.1
  have hmul := mul_le_mul_of_nonneg_left hk' (show 0 ≤ 64*w.bound*r^3 by positivity)
  nlinarith

end SFLean.Full.W.DEDUP03
