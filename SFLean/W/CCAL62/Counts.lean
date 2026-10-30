module

public import SFLean.Full.Contrib.CCAL.Global
public import SFLean.W.THW045.Closure

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL62

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL

def gridTransform {j : ℕ} (l : ℝ) (X : Config j) : Config j :=
  fun i c => X i c / l - 1 / 2

theorem cellIndex_gridTransform {j : ℕ} (l : ℝ) (X : Config j) (i : Fin j) :
    cellIndex (.container univ) (gridTransform l X i) = gridIndex l (X i) := by
  change (fun c => ⌊(X i c / l - 1 / 2) + 1 / 2⌋) = (fun c => ⌊X i c / l⌋)
  simp only [sub_add_cancel]

theorem gridCount_eq_cellCount {j : ℕ} (l : ℝ) (I : Finset (Fin j))
    (v : Site) (X : Config j) :
    gridCount l I v X = cellCount (.container univ) I v (gridTransform l X) := by
  simp only [gridCount, cellCount, cellIndex_gridTransform]

theorem gridPairs_eq_pairCount {j : ℕ} (l : ℝ) (I : Finset (Fin j))
    (X : Config j) :
    gridPairs l I X = pairCount (.container univ) I (gridTransform l X) := by
  simp only [gridPairs, pairCount, gridCount_eq_cellCount]

theorem gridPairs_eq_sum_labels {j : ℕ} (l : ℝ) (I : Finset (Fin j))
    (X : Config j) :
    gridPairs l I X = ∑ i ∈ I, ((gridCount l I (gridIndex l (X i)) X : ℝ) - 1) := by
  rw [gridPairs_eq_pairCount, THW045.pairCount_eq_sum_labels]
  simp only [cellIndex_gridTransform, ← gridCount_eq_cellCount]

theorem gridPairs_nonneg {j : ℕ} (l : ℝ) (I : Finset (Fin j)) (X : Config j) :
    0 ≤ gridPairs l I X := by
  rw [gridPairs_eq_pairCount]
  exact THW045.pairCount_nonneg _ _ _

theorem gridPairs_le_card_sq {j : ℕ} (l : ℝ) (I : Finset (Fin j)) (X : Config j) :
    gridPairs l I X ≤ (I.card : ℝ) ^ 2 := by
  rw [gridPairs_eq_pairCount]
  exact THW045.pairCount_le_card_sq _ _ _

theorem measurable_gridIndex (l : ℝ) : Measurable (gridIndex l) := by
  unfold SFLean.Full.Contrib.CCAL.gridIndex
  exact Measurable.of_eval fun c =>
    ((measurable_pi_apply c : Measurable (fun x : Point => x c)).div_const l).floor

theorem measurable_gridPairs {j : ℕ} (l : ℝ) (I : Finset (Fin j)) :
    Measurable (gridPairs l I) := by
  simp_rw [show gridPairs l I =
    (fun X => pairCount (.container univ) I (gridTransform l X)) from
      funext (gridPairs_eq_pairCount l I)]
  apply (THW045.measurable_pairCount (.container univ) I).comp
  apply Continuous.measurable
  unfold gridTransform
  fun_prop

theorem integrable_gridPairs {U : Set Point} {j : ℕ} (l : ℝ)
    (I : Finset (Fin j)) (u : Jet (.container U) j) :
    Integrable (fun X => gridPairs l I X * ‖u.1 X‖ ^ 2)
      (configLaw (.container U) j) := by
  apply ((Lp.memLp u.1).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).bdd_mul
    (measurable_gridPairs l I).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg (gridPairs_nonneg l I X)]
    exact gridPairs_le_card_sq l I X

theorem continuous_gridPairs_integral (U : Set Point) {j : ℕ} (l : ℝ)
    (I : Finset (Fin j)) :
    Continuous (fun v : Scalar (.container U) j =>
      ∫ X, gridPairs l I X * ‖v X‖ ^ 2 ∂configLaw (.container U) j) := by
  let ν := (configLaw (.container U) j).withDensity
    (fun X => ENNReal.ofReal (gridPairs l I X))
  have hν : ν ≤ ENNReal.ofReal ((I.card : ℝ) ^ 2) • configLaw (.container U) j := by
    rw [← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall fun X =>
      ENNReal.ofReal_le_ofReal (gridPairs_le_card_sq l I X))
  let R : Scalar (.container U) j →L[ℝ] Lp ℂ 2 ν :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hν
  have hR (v : Scalar (.container U) j) : ‖R v‖ ^ 2 =
      ∫ X, gridPairs l I X * ‖v X‖ ^ 2 ∂configLaw (.container U) j := by
    rw [THW045.norm_sq_eq_integral]
    have hae : R v =ᵐ[ν] v :=
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hν v
    calc
      _ = ∫ X, ‖v X‖ ^ 2 ∂ν := integral_congr_ae (hae.mono fun _ h => by rw [h])
      _ = _ := by
        rw [integral_withDensity_eq_integral_toReal_smul
          (measurable_gridPairs l I).ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        simp only [ENNReal.toReal_ofReal (gridPairs_nonneg l I _), smul_eq_mul]
  exact (R.continuous.norm.pow 2).congr fun v => hR v

theorem continuous_vectorExpect_gridPairs (U : Set Point) {j : ℕ} (l : ℝ)
    (I : Finset (Fin j)) :
    Continuous (fun u : Jet (.container U) j => vectorExpect u (gridPairs l I)) :=
  (continuous_gridPairs_integral U l I).comp continuous_fst

end SFLean.Full.W.CCAL62
