module

public import SFLean.W.ARM15.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.ARM15
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW036

def relevantLabels {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (X : Config j) : Finset (Fin j) := by
  classical
  exact Finset.univ.filter (fun i =>
    ∃ y ∈ tsupport w.value, distance (.torus L) (X i) y ≤ 2*r)

theorem relevantLabels_card {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (X : Config j) : (relevantLabels L r w X).card = localOccupancy (.torus L) r w X :=
  rfl

theorem mem_relevantLabels {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (X : Config j) (y : Point) (hy : w.value y ≠ 0) (i : Fin j)
    (hi : y ∈ cutoffBall L r (X i)) : i ∈ relevantLabels L r w X := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, y, subset_tsupport w.value hy, ?_⟩
  rw [distance_symm]
  exact le_of_lt hi

theorem minimumCutoff_eq_one_of_far {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (X : Config j) (y : Point) (hfar : ∀ i, 2*r ≤ distance g y (X i)) :
    minimumCutoff g r X y = 1 := by
  apply le_antisymm (minimumCutoff_le_one g r X y)
  apply le_csInf (insert_nonempty _ _)
  rintro d (hd | ⟨i, rfl⟩)
  · subst d
    exact le_rfl
  · exact (insertionCutoff_eq_one hr (hfar i)).ge

theorem mass_loss_pointwise {j : ℕ} (L : OAI.HardSphere.Length) {r : ℝ}
    (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.torus L) w) (X : Config j)
    (y : Point) :
    w.value y ^ 2 ≤ rawOrbital (.torus L) r w X y ^ 2 +
      w.bound * ∑ i ∈ relevantLabels L r w X,
        (cutoffBall L r (X i)).indicator (fun _ => (1 : ℝ)) y := by
  classical
  have hind (i : Fin j) :
      0 ≤ (cutoffBall L r (X i)).indicator (fun _ => (1 : ℝ)) y :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hsum : 0 ≤ ∑ i ∈ relevantLabels L r w X,
      (cutoffBall L r (X i)).indicator (fun _ => (1 : ℝ)) y :=
    Finset.sum_nonneg (fun i _ => hind i)
  have hb : 0 ≤ w.bound := hw.2.2.2.2.1
  by_cases hnear : ∃ i ∈ relevantLabels L r w X, y ∈ cutoffBall L r (X i)
  · obtain ⟨i, hi, hy⟩ := hnear
    have hs := Finset.single_le_sum (f := fun i =>
      (cutoffBall L r (X i)).indicator (fun _ => (1 : ℝ)) y)
      (fun i _ => hind i) hi
    rw [Set.indicator_of_mem hy] at hs
    have hmul := mul_le_mul_of_nonneg_left hs hb
    have hwB := hw.2.2.2.2.2.1 y
    nlinarith [sq_nonneg (rawOrbital (.torus L) r w X y)]
  · by_cases hy : w.value y = 0
    · rw [hy, zero_pow (by decide : 2 ≠ 0)]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hb hsum)
    · have hfar : ∀ i, 2*r ≤ distance (.torus L) y (X i) := by
        intro i
        by_contra hi
        have hi' : y ∈ cutoffBall L r (X i) := lt_of_not_ge hi
        exact hnear ⟨i, mem_relevantLabels L r w X y hy i hi', hi'⟩
      rw [rawOrbital_eq_mul_minimumCutoff,
        minimumCutoff_eq_one_of_far (.torus L) hr X y hfar, mul_one]
      exact le_add_of_nonneg_right (mul_nonneg hb hsum)

theorem cutoffBall_sum_integrable {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ)
    (X : Config j) (J : Finset (Fin j)) :
    Integrable (fun y => ∑ i ∈ J,
      (cutoffBall L r (X i)).indicator (fun _ => (1 : ℝ)) y) (pointLaw (.torus L)) := by
  let : IsFiniteMeasure (pointLaw (.torus L)) :=
    ⟨by rw [SFLean.Full.W.THW051.torus_pointLaw_univ]; exact ENNReal.ofReal_lt_top⟩
  exact integrable_finsetSum J (fun i _ =>
    (integrable_const (1 : ℝ)).indicator (cutoffBall_measurable L r (X i)))

theorem cutoffBall_sum_integral_le {j : ℕ} (L : OAI.HardSphere.Length) {r : ℝ}
    (hr : 0 < r) (X : Config j) (J : Finset (Fin j)) :
    (∫ y, ∑ i ∈ J, (cutoffBall L r (X i)).indicator (fun _ => (1 : ℝ)) y
      ∂pointLaw (.torus L)) ≤ (J.card : ℝ)*(64*r^3) := by
  let : IsFiniteMeasure (pointLaw (.torus L)) :=
    ⟨by rw [SFLean.Full.W.THW051.torus_pointLaw_univ]; exact ENNReal.ofReal_lt_top⟩
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_const (1 : ℝ)).indicator (cutoffBall_measurable L r (X i)))]
  calc
    _ = ∑ i ∈ J, (pointLaw (.torus L)).real (cutoffBall L r (X i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_indicator_one (cutoffBall_measurable L r (X i))
    _ ≤ ∑ _i ∈ J, 64*r^3 :=
      Finset.sum_le_sum (fun i _ => cutoffBall_volume_le L hr (X i))
    _ = _ := by simp

theorem fiberMass_lower {j : ℕ} (L : OAI.HardSphere.Length) {r : ℝ}
    (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.torus L) w) (X : Config j) :
    1 - 64*w.bound*(localOccupancy (.torus L) r w X : ℝ)*r^3 ≤
      fiberMass (.torus L) r w X := by
  have hf := rawOrbital_sq_integrable (.torus L) r w hw X
  have hi := cutoffBall_sum_integrable L r X (relevantLabels L r w X)
  have h := integral_mono hw.2.2.1 (hf.add (hi.const_mul w.bound))
    (mass_loss_pointwise L hr w hw X)
  simp only [Pi.add_apply] at h
  rw [hw.2.2.2.1, integral_add hf (hi.const_mul w.bound), integral_const_mul] at h
  have hh := mul_le_mul_of_nonneg_left
    (cutoffBall_sum_integral_le L hr X (relevantLabels L r w X)) hw.2.2.2.2.1
  rw [relevantLabels_card] at hh
  unfold fiberMass
  nlinarith

theorem CutoffMassStatement_holds : SFLean.Full.Contrib.ARM.CutoffMassStatement := by
  refine ⟨64, by norm_num, ?_⟩
  intro L _ r w hr hw j k hs X hk
  refine ⟨rawOrbital_sq_integrable (.torus L) r w hw X, ?_⟩
  have hz := fiberMass_lower L hr w hw X
  have hk' : (localOccupancy (.torus L) r w X : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hk
  have hb : 0 ≤ w.bound := hw.2.2.2.2.1
  have hmul := mul_le_mul_of_nonneg_left hk' (show 0 ≤ 64*w.bound*r^3 by positivity)
  nlinarith

end SFLean.Full.W.ARM15
