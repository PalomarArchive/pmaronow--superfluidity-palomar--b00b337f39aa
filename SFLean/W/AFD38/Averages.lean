module

public import SFLean.W.AFD38.ShellLaw
public import SFLean.W.AFD38.CellSums

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD38
open Thermal.Energy Thermal.Spatial

def shellPairs {j : ℕ} (g : Geometry) (A : Finset Site) (h : ℝ) (X : Config j) : ℝ :=
  cellSum g (fun v => if distanceTo g A (sitePoint v)+1 ≤ h then 1 else 0) X

def shellCount {j : ℕ} (g : Geometry) (A : Finset Site) (h : ℝ) (X : Config j) : ℝ :=
  particleSum (fun x => if distanceTo g A x < h+1 then 1 else 0) X

theorem cutoff_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (P : α → Prop) [DecidablePred P]
    (hP : MeasurableSet {z | P z}) :
    Integrable (fun z => (if P z then 1 else 0 : ℝ)) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    (Measurable.ite hP measurable_const measurable_const).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by split_ifs <;> norm_num

theorem shellPairs_product_integrable {g : Geometry} {j : ℕ}
    (σ : State g j) {r : ℝ} (hσ : stateValid r univ σ) (A : Finset Site) :
    Integrable (fun z : ℝ × Config j => shellPairs g A z.1 z.2)
      (shellLaw.prod (positionLaw σ)) := by
  have := shellLaw_probability
  have := THW061.stateValid_positionLaw_probability σ r univ hσ
  exact integrable_cellSum _ g
    (fun (z : ℝ × Config j) v => if distanceTo g A (sitePoint v)+1 ≤ z.1 then 1 else 0)
    Prod.snd
    (fun v => by
      exact Measurable.ite (measurableSet_le measurable_const
        (show Measurable (fun z : ℝ × Config j => z.1) from measurable_fst))
        measurable_const measurable_const) measurable_snd
    (fun z v => by split_ifs <;> norm_num)

theorem shellCount_product_integrable {g : Geometry} {j : ℕ}
    (σ : State g j) {r : ℝ} (hσ : stateValid r univ σ) (A : Finset Site) :
    Integrable (fun z : ℝ × Config j => shellCount g A z.1 z.2)
      (shellLaw.prod (positionLaw σ)) := by
  have := shellLaw_probability
  have := THW061.stateValid_positionLaw_probability σ r univ hσ
  unfold shellCount particleSum
  apply integrable_finsetSum Finset.univ
  intro i hi
  apply cutoff_integrable
  exact measurableSet_lt ((THW056.measurable_distanceTo g A).comp
    ((measurable_pi_apply i).comp measurable_snd)) (measurable_fst.add_const 1)

theorem shellPairs_average_config {j : ℕ} (g : Geometry) (A : Finset Site) (X : Config j) :
    (∫ h, shellPairs g A h X ∂shellLaw) = Real.exp (-1) * weightedPairs g A X := by
  have := shellLaw_probability
  simp_rw [shellPairs, cellSum_labels]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const]
    have he (v : Site) :
        (∫ h, (if distanceTo g A (sitePoint v)+1 ≤ h then 1 else 0 : ℝ) ∂shellLaw) =
          Real.exp (-1) * Real.exp (-distanceTo g A (sitePoint v)) := by
      rw [shell_tail_closed, max_eq_right (by linarith [distanceTo_nonneg g A (sitePoint v)]),
        ← Real.exp_add]
      congr 1
      ring
    simp_rw [he]
    change _ = Real.exp (-1) * cellSum g (fun v => Real.exp (-distanceTo g A (sitePoint v))) X
    rw [cellSum_labels, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · intro i hi
    apply Integrable.mul_const
    exact cutoff_integrable shellLaw _ (measurableSet_le measurable_const measurable_id)

theorem shellPairs_average {g : Geometry} {j : ℕ} (σ : State g j)
    {r : ℝ} (hσ : stateValid r univ σ) (A : Finset Site) :
    (∫ h, expect σ (shellPairs g A h) ∂shellLaw) =
      Real.exp (-1) * expect σ (weightedPairs g A) := by
  have := shellLaw_probability
  have := THW061.stateValid_positionLaw_probability σ r univ hσ
  simp only [expect]
  rw [integral_integral_swap (shellPairs_product_integrable σ hσ A)]
  simp_rw [shellPairs_average_config]
  exact integral_const_mul _ _

theorem shellCount_average_config {j : ℕ} (g : Geometry) (A : Finset Site)
    (hA : A.Nonempty) (X : Config j) :
    (∫ h, shellCount g A h X ∂shellLaw) ≤ Real.exp 1 * weightedCount g A X := by
  have := shellLaw_probability
  unfold shellCount particleSum
  rw [integral_finsetSum]
  · rw [weightedCount, ite_eq_right hA.ne_empty, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact shell_tail_bound _
  · intro i hi
    exact cutoff_integrable shellLaw _
      (measurableSet_lt measurable_const (measurable_id.add_const 1))

theorem weightedCount_integrable {g : Geometry} {j : ℕ} (σ : State g j)
    {r : ℝ} (hσ : stateValid r univ σ) (A : Finset Site) :
    Integrable (weightedCount g A) (positionLaw σ) := by
  have := THW061.stateValid_positionLaw_probability σ r univ hσ
  apply (integrable_const (j : ℝ)).mono'
    (THW056.measurable_weightedCount g A).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro X
  unfold weightedCount
  split_ifs
  · simp
  · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)]
    calc
      _ ≤ ∑ _i : Fin j, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr (distanceTo_nonneg g A (X i)))
      _ = _ := by simp

theorem shellCount_average {g : Geometry} {j : ℕ} (σ : State g j)
    {r : ℝ} (hσ : stateValid r univ σ) (A : Finset Site) (hA : A.Nonempty) :
    (∫ h, expect σ (shellCount g A h) ∂shellLaw) ≤
      Real.exp 1 * expect σ (weightedCount g A) := by
  have := shellLaw_probability
  have := THW061.stateValid_positionLaw_probability σ r univ hσ
  have hf := shellCount_product_integrable σ hσ A
  simp only [expect]
  rw [integral_integral_swap hf]
  calc
    _ ≤ ∫ X, Real.exp 1 * weightedCount g A X ∂positionLaw σ :=
      integral_mono hf.integral_prod_right
        ((weightedCount_integrable σ hσ A).const_mul _) (shellCount_average_config g A hA)
    _ = _ := integral_const_mul _ _

theorem weightedPairs_nonneg {j : ℕ} (g : Geometry) (A : Finset Site) (X : Config j) :
    0 ≤ weightedPairs g A X := cellSum_nonneg g _ (fun _ => (Real.exp_pos _).le) X

end SFLean.Full.W.AFD38
