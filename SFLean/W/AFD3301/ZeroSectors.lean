module

public import SFLean.W.AFD3301.ColorMoments
public import SFLean.Full.Contrib.AFD3301.PositiveInsideLaw

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD3301
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open Contrib.AFD33 Contrib.AFD3301
open SFLean.Full.W.AFD33

theorem measurable_initialConfig {J : ℕ} (j : Fin (J+1)) : Measurable (initialConfig j) := by
  apply Measurable.of_eval
  intro i
  exact measurable_pi_apply (Fin.castLE (Nat.le_of_lt_succ j.isLt) i)

theorem sectorFactor_sq_bounds {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (k : ℕ) (X : Config J) :
    0 ≤ sectorFactor m k X ^ 2 ∧ sectorFactor m k X ^ 2 ≤ 1 := by
  rw [THW063.sectorFactor_sq]
  exact THW063.subsetMask_bounds hm _ X

theorem integrable_sectorFactor_sq {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} {r : ℝ} {σ : State g J}
    (hσ : stateValid r univ σ) (k : ℕ) :
    Integrable (fun X => sectorFactor m k X ^ 2) (positionLaw σ) := by
  simpa only [THW063.sectorFactor_sq] using
    THW063.subsetMask_integrable hm σ hσ (Finset.univ.filter (fun i : Fin J => i.val < k))

theorem expect_sector_test_zero {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} {r : ℝ} {σ : State g J}
    (hσ : stateValid r univ σ) (j : Fin (J+1))
    (hz : expect σ (fun X => sectorFactor m j.val X ^ 2) = 0)
    (f : Config j.val → ℝ) (C : ℝ) (_hC : 0 ≤ C)
    (hf : Measurable f) (hb : ∀ X, 0 ≤ f X ∧ f X ≤ C) :
    expect σ (fun X => sectorFactor m j.val X ^ 2 * f (initialConfig j X)) = 0 := by
  have := THW063.positionLaw_probability σ hσ
  have hms : Measurable (fun X : Config J => sectorFactor m j.val X ^ 2) := by
    simpa only [THW063.sectorFactor_sq] using
      THW063.subsetMask_measurable hm (Finset.univ.filter (fun i : Fin J => i.val < j.val))
  have hmul : Integrable
      (fun X => sectorFactor m j.val X ^ 2 * f (initialConfig j X)) (positionLaw σ) := by
    apply (integrable_const C).mono'
      (hms.mul (hf.comp (measurable_initialConfig j))).aestronglyMeasurable
    apply ae_of_all
    intro X
    have hs := sectorFactor_sq_bounds hm j.val X
    have hb' := hb (initialConfig j X)
    change ‖sectorFactor m j.val X ^ 2 * f (initialConfig j X)‖ ≤ C
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 hb'.1)]
    calc
      _ ≤ 1 * f (initialConfig j X) := mul_le_mul_of_nonneg_right hs.2 hb'.1
      _ ≤ C := by simpa using hb'.2
  apply le_antisymm
  · calc
      _ ≤ ∫ X, C * sectorFactor m j.val X ^ 2 ∂positionLaw σ := by
        apply integral_mono hmul ((integrable_sectorFactor_sq hm hσ j.val).const_mul C)
        intro X
        have hs := sq_nonneg (sectorFactor m j.val X)
        have hb' := (hb (initialConfig j X)).2
        nlinarith
      _ = 0 := by rw [integral_const_mul]; change C * expect σ _ = 0; rw [hz, mul_zero]
  · exact integral_nonneg fun X => mul_nonneg (sq_nonneg _) (hb _).1

theorem ColorInsidePositionLawStatement_of_positive
    (hpositive : ColorPositiveInsidePositionLawStatement) : ColorInsidePositionLawStatement := by
  intro p hp J O m σ l hm hσ hk hl hloc j f C hC hf hb
  by_cases hj : 0 < l.weight j
  · exact hpositive p hp J O m σ l hm hσ hk hl hloc j hj f C hC hf hb
  · have hw : l.weight j = 0 := le_antisymm (le_of_not_gt hj) (hloc.1 j)
    have hc : 0 < (J.choose j.val : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j.isLt)
    have hz : expect σ (fun X => sectorFactor m j.val X ^ 2) = 0 := by
      have he := hl.1 j
      rw [hw] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (ne_of_gt hc)
    rw [hw, zero_mul, expect_sector_test_zero hm hσ j hz f C hC hf hb, mul_zero]


end SFLean.Full.W.AFD3301
