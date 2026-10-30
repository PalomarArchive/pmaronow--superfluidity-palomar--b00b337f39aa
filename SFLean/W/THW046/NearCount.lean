module

public import SFLean.Full.Thermal.Energy.Kinetic

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW046

open SFLean.Full.Thermal.Energy

theorem continuous_distance (g : Geometry) :
    Continuous (fun z : Point × Point => distance g z.1 z.2) := by
  cases g with
  | torus L =>
      unfold distance OAI.HardSphere.torusDistance
      fun_prop
  | container U =>
      unfold distance
      fun_prop

theorem measurable_near_partner {j : ℕ} (g : Geometry) (I : Finset (Fin j))
    (s : ℝ) (i : Fin j) :
    MeasurableSet {X : Config j | ∃ k ∈ I, k ≠ i ∧ distance g (X i) (X k) ≤ 2*s} := by
  simp only [Set.setOf_exists, Set.setOf_and]
  refine MeasurableSet.iUnion (fun k => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ?_))
  have hc : Continuous (fun X : Config j => (X i, X k)) :=
    (continuous_apply i).prodMk (continuous_apply k)
  exact measurableSet_le ((continuous_distance g).comp hc).measurable measurable_const

theorem measurable_nearCount {j : ℕ} (g : Geometry) (I : Finset (Fin j)) (s : ℝ) :
    Measurable (nearCount g I s) := by
  have h (i : Fin j) : Measurable (fun X : Config j =>
      if ∃ k ∈ I, k ≠ i ∧ distance g (X i) (X k) ≤ 2*s then (1 : ℕ) else 0) :=
    Measurable.ite (measurable_near_partner g I s i) measurable_const measurable_const
  change Measurable (fun X => nearCount g I s X)
  simpa only [nearCount, Finset.card_eq_sum_ones, Finset.sum_filter] using
    Finset.measurable_sum (s := I) (fun i _ => h i)

theorem nearCount_le_card {j : ℕ} (g : Geometry) (I : Finset (Fin j))
    (s : ℝ) (X : Config j) : nearCount g I s X ≤ I.card :=
  Finset.card_filter_le _ _

theorem scalar_bounded_weight_integrable {g : Geometry} {j : ℕ} (u : Scalar g j)
    {f : Config j → ℝ} {B : ℝ} (hf : Measurable f) (hB : ∀ X, |f X| ≤ B) :
    Integrable (fun X => f X * ‖u X‖^2) (configLaw g j) := by
  have hi := ((Lp.memLp u).integrable_norm_pow (by norm_num)).const_mul B
  apply hi.mono'
    (hf.mul ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2)).aestronglyMeasurable
  exact Eventually.of_forall fun X => by
    change ‖f X * ‖u X‖^2‖ ≤ B * ‖u X‖^2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖u X‖)]
    exact mul_le_mul_of_nonneg_right (hB X) (sq_nonneg _)

theorem nearCount_integrable {g : Geometry} {j : ℕ}
    (I : Finset (Fin j)) (s : ℝ) (u : Jet g j) :
    Integrable (fun X => (nearCount g I s X : ℝ) * ‖u.1 X‖^2) (configLaw g j) := by
  apply scalar_bounded_weight_integrable u.1
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (measurable_nearCount g I s)) (B := I.card)
  intro X
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  change (nearCount g I s X : ℝ) ≤ (I.card : ℝ)
  exact_mod_cast nearCount_le_card g I s X

theorem nearCount_eq_zero_of_card_le_one {j : ℕ} (g : Geometry)
    (I : Finset (Fin j)) (s : ℝ) (hI : I.card ≤ 1) (X : Config j) :
    nearCount g I s X = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hi, k, hk, hki, _⟩ := Finset.mem_filter.mp hi
  exact hki ((Finset.card_le_one.mp hI) k hk i hi)

theorem selectedKinetic_nonneg {g : Geometry} {j : ℕ}
    (I : Finset (Fin j)) (u : Jet g j) : 0 ≤ selectedKinetic I u := by
  unfold selectedKinetic
  positivity

theorem nearEnergy_of_card_le_one {g : Geometry} {j : ℕ}
    (I : Finset (Fin j)) (r s : ℝ) (u : Jet g j) (hI : I.card ≤ 1) :
    Integrable (fun X => (nearCount g I s X : ℝ) * ‖u.1 X‖^2) (configLaw g j) ∧
      nearConstant * r / s^3 * vectorExpect u (fun X => nearCount g I s X) ≤
        selectedKinetic I u := by
  refine ⟨nearCount_integrable I s u, ?_⟩
  simp only [vectorExpect, nearCount_eq_zero_of_card_le_one g I s hI,
    Nat.cast_zero, zero_mul, integral_zero, mul_zero]
  exact selectedKinetic_nonneg I u

end SFLean.Full.W.THW046
