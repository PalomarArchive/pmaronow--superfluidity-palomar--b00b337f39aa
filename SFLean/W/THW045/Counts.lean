module

public import SFLean.Full.Thermal.Energy.Kinetic
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW045

open SFLean.Full.Thermal.Energy

theorem cellCount_eq_zero_of_not_mem_image {g : Geometry} {j : ℕ}
    (I : Finset (Fin j)) (X : Config j) (v : Site)
    (hv : v ∉ I.image (fun i => cellIndex g (X i))) :
    cellCount g I v X = 0 := by
  classical
  simp only [cellCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi hvi
  exact hv (Finset.mem_image.mpr ⟨i, hi, hvi⟩)

theorem pairCount_eq_sum_sites (g : Geometry) {j : ℕ}
    (I : Finset (Fin j)) (X : Config j) :
    pairCount g I X = ∑ v ∈ I.image (fun i => cellIndex g (X i)),
      (cellCount g I v X : ℝ) * ((cellCount g I v X : ℝ) - 1) := by
  classical
  apply tsum_eq_sum
  intro v hv
  rw [cellCount_eq_zero_of_not_mem_image I X v hv]
  simp

theorem pairCount_eq_sum_labels (g : Geometry) {j : ℕ}
    (I : Finset (Fin j)) (X : Config j) :
    pairCount g I X =
      ∑ i ∈ I, ((cellCount g I (cellIndex g (X i)) X : ℝ) - 1) := by
  classical
  rw [pairCount_eq_sum_sites]
  calc
    _ = ∑ v ∈ I.image (fun i => cellIndex g (X i)),
        ∑ i ∈ I.filter (fun i => cellIndex g (X i) = v),
          ((cellCount g I v X : ℝ) - 1) := by
      simp only [Finset.sum_const, nsmul_eq_mul, cellCount]
    _ = ∑ v ∈ I.image (fun i => cellIndex g (X i)),
        ∑ i ∈ I.filter (fun i => cellIndex g (X i) = v),
          ((cellCount g I (cellIndex g (X i)) X : ℝ) - 1) := by
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun i hi => Finset.mem_image_of_mem _ hi) _

theorem cellCount_le_card (g : Geometry) {j : ℕ}
    (I : Finset (Fin j)) (v : Site) (X : Config j) :
    cellCount g I v X ≤ I.card := Finset.card_filter_le _ _

theorem cellCount_pos_of_mem (g : Geometry) {j : ℕ}
    (I : Finset (Fin j)) (X : Config j) {i : Fin j} (hi : i ∈ I) :
    1 ≤ cellCount g I (cellIndex g (X i)) X := by
  classical
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩

theorem pairCount_nonneg (g : Geometry) {j : ℕ}
    (I : Finset (Fin j)) (X : Config j) : 0 ≤ pairCount g I X := by
  classical
  rw [pairCount_eq_sum_labels]
  apply Finset.sum_nonneg
  intro i hi
  have h : (1 : ℝ) ≤ cellCount g I (cellIndex g (X i)) X := by
    exact_mod_cast cellCount_pos_of_mem g I X hi
  linarith

theorem pairCount_le_card_sq (g : Geometry) {j : ℕ}
    (I : Finset (Fin j)) (X : Config j) : pairCount g I X ≤ (I.card : ℝ) ^ 2 := by
  classical
  rw [pairCount_eq_sum_labels]
  calc
    _ ≤ ∑ _i ∈ I, (I.card : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have h : (cellCount g I (cellIndex g (X i)) X : ℝ) ≤ I.card := by
        exact_mod_cast cellCount_le_card g I _ X
      linarith
    _ = _ := by simp [sq]

theorem measurable_cellIndex (g : Geometry) : Measurable (cellIndex g) := by
  cases g with
  | torus L =>
    apply Measurable.of_eval
    intro c
    exact (measurable_of_countable (fun z : ℤ => z % ⌊L.val⌋)).comp
      (((measurable_pi_apply c : Measurable (fun x : Point => x c)).add_const
        (1 / 2 : ℝ)).floor)
  | container U =>
    exact Measurable.of_eval fun c =>
      ((measurable_pi_apply c : Measurable (fun x : Point => x c)).add_const
        (1 / 2 : ℝ)).floor

theorem cellCount_eq_sum_ite (g : Geometry) {j : ℕ}
    (I : Finset (Fin j)) (v : Site) (X : Config j) :
    (cellCount g I v X : ℝ) =
      ∑ i ∈ I, if cellIndex g (X i) = v then (1 : ℝ) else 0 := by
  classical
  exact (Finset.sum_boole _ _).symm

theorem measurable_pairCount (g : Geometry) {j : ℕ}
    (I : Finset (Fin j)) : Measurable (pairCount g I) := by
  classical
  simp_rw [show pairCount g I = fun X =>
    ∑ i ∈ I, ((cellCount g I (cellIndex g (X i)) X : ℝ) - 1) from
      funext (pairCount_eq_sum_labels g I)]
  apply Finset.measurable_sum
  intro i hi
  simp_rw [cellCount_eq_sum_ite]
  apply Measurable.sub_const
  apply Finset.measurable_sum
  intro k hk
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_eq_fun
    ((measurable_cellIndex g).comp (measurable_pi_apply k))
    ((measurable_cellIndex g).comp (measurable_pi_apply i))

theorem integrable_pairCount (g : Geometry) {j : ℕ}
    (I : Finset (Fin j)) (u : Jet g j) :
    Integrable (fun X => pairCount g I X * ‖u.1 X‖ ^ 2) (configLaw g j) := by
  apply ((Lp.memLp u.1).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).bdd_mul
    (measurable_pairCount g I).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pairCount_nonneg g I X)]
    exact pairCount_le_card_sq g I X

end SFLean.Full.W.THW045
