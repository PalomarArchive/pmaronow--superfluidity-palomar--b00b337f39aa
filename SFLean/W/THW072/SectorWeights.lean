module

public import SFLean.W.THW072.DensitySpectral

@[expose] public section

noncomputable section

open Classical MeasureTheory
open scoped BigOperators ENNReal Topology

namespace SFLean.Full.W.THW072

open Thermal.Energy Thermal.Spatial

theorem scalar_integral_norm_sq {g : Geometry} {j : ℕ} (u : Scalar g j) :
    (∫ X, ‖u X‖ ^ 2 ∂configLaw g j) = ‖u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

theorem scalar_lintegral_norm_sq {g : Geometry} {j : ℕ} (u : Scalar g j) :
    (∫⁻ X, ENNReal.ofReal (‖u X‖ ^ 2) ∂configLaw g j) = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp u).integrable_norm_pow (by decide))
    (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    scalar_integral_norm_sq]

theorem positionLaw_isProbability {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) : IsProbabilityMeasure (positionLaw σ) := by
  refine ⟨?_⟩
  change (configLaw g j).withDensity
    (fun X => ∑' k, ENNReal.ofReal (σ.weight k * ‖(σ.vector k).1 X‖ ^ 2)) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_tsum]
  · have hterm (k : ℕ) : (∫⁻ X, ENNReal.ofReal
        (σ.weight k * ‖(σ.vector k).1 X‖ ^ 2) ∂configLaw g j) =
        ENNReal.ofReal (σ.weight k) := by
      simp_rw [ENNReal.ofReal_mul (hσ.1 k)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, scalar_lintegral_norm_sq]
      by_cases hk : 0 < σ.weight k
      · rw [hσ.2.2.1 k hk]
        simp
      · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
        simp [hz]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg hσ.1 hσ.2.1.summable, hσ.2.1.tsum_eq]
    simp
  · intro k
    exact ((Lp.aestronglyMeasurable (σ.vector k).1).norm.pow 2).aemeasurable.const_mul
      (σ.weight k) |>.ennreal_ofReal

theorem masks_inside_sq_le_one {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (x : Point) : m.inside x ^ 2 ≤ 1 := by
  nlinarith [hm.2.2.2.1 x, sq_nonneg (m.outside x)]

theorem masks_outside_sq_le_one {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (x : Point) : m.outside x ^ 2 ≤ 1 := by
  nlinarith [hm.2.2.2.1 x, sq_nonneg (m.inside x)]

theorem sectorFactor_sq_le_one {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (j : ℕ) (X : Config J) :
    sectorFactor m j X ^ 2 ≤ 1 := by
  rw [sectorFactor, ← Finset.prod_pow]
  apply Finset.prod_le_one₀
  · intro i _
    exact sq_nonneg _
  · intro i _
    split_ifs
    · exact masks_inside_sq_le_one hm _
    · exact masks_outside_sq_le_one hm _

theorem sectorFactor_continuous {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (j : ℕ) :
    Continuous (fun X : Config J => sectorFactor m j X) := by
  obtain ⟨L, hi, ho⟩ := hm.1
  apply continuous_finsetProd
  intro i _
  split_ifs
  · exact hi.continuous.comp (continuous_apply i)
  · exact ho.continuous.comp (continuous_apply i)

def sectorWeight {g : Geometry} {J : ℕ} (σ : State g J) (m : Masks)
    (j : Fin (J+1)) : ℝ :=
  (Nat.choose J j.val : ℝ) * expect σ (fun X => sectorFactor m j.val X ^ 2)

theorem sectorWeight_nonneg {g : Geometry} {J : ℕ} (σ : State g J)
    (m : Masks) (j : Fin (J+1)) : 0 ≤ sectorWeight σ m j := by
  exact mul_nonneg (Nat.cast_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)

theorem localizationRelation_weight_nonneg {g : Geometry} {J : ℕ} {σ : State g J}
    {m : Masks} {l : LocalizationData g J} (hl : localizationRelation σ m l)
    (j : Fin (J+1)) : 0 ≤ l.weight j := by
  rw [hl.1 j]
  exact sectorWeight_nonneg σ m j

theorem sectorFactor_sq_integrable {g : Geometry} {J : ℕ} {σ : State g J}
    {O : Set Point} {m : Masks} (hσ : spectralStateValid σ) (hm : masksValid g O m)
    (j : ℕ) : Integrable (fun X => sectorFactor m j X ^ 2) (positionLaw σ) := by
  let := positionLaw_isProbability hσ
  apply Integrable.mono' (integrable_const (1 : ℝ))
    ((sectorFactor_continuous hm j).pow 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sectorFactor_sq_le_one hm j X

theorem sectorWeight_le_choose {g : Geometry} {J : ℕ} {σ : State g J}
    {O : Set Point} {m : Masks} (hσ : spectralStateValid σ) (hm : masksValid g O m)
    (j : Fin (J+1)) : sectorWeight σ m j ≤ (Nat.choose J j.val : ℝ) := by
  let := positionLaw_isProbability hσ
  have h := integral_mono (sectorFactor_sq_integrable hσ hm j.val)
    (integrable_const (1 : ℝ)) (sectorFactor_sq_le_one hm j.val)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) h

theorem vacuumLocalization {g : Geometry} (σ : State g 0)
    (m : Masks) (hσ : spectralStateValid σ) :
    ∃ l : LocalizationData g 0, localizationRelation σ m l ∧
      (∀ j, 0 ≤ l.weight j) ∧ (∑ j, l.weight j) = 1 ∧
      ∀ j, 0 < l.weight j → densityState (l.inside j) ∧ densityState (l.outside j) := by
  let : IsProbabilityMeasure (configLaw g 0) := ⟨Measure.pi_empty_univ _⟩
  let := positionLaw_isProbability hσ
  let l : LocalizationData g 0 :=
    { weight := fun _ => 1
      inside := Fin.cases σ (fun i => Fin.elim0 i)
      outside := fun j => by simpa only [Nat.zero_sub] using σ }
  refine ⟨l, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro j
      fin_cases j
      simp [l, sectorFactor, expect]
    · intro j hj
      fin_cases j
      constructor
      · filter_upwards [] with X
        filter_upwards [] with Y
        have hk : (fun Z : Config 0 => sectorKernel σ m 0
            (joinConfig (Nat.zero_le 0) X Z) (joinConfig (Nat.zero_le 0) Y Z)) =
            fun _ => stateKernel σ X Y := by
          funext Z
          simp only [sectorKernel, sectorFactor, Finset.prod_empty,
            Finset.univ_eq_empty, Nat.choose_zero_right, Nat.cast_one,
            Complex.ofReal_one, one_mul, mul_one]
          congr 1 <;> exact Subsingleton.elim _ _
        change Integrable _ _ ∧ stateKernel σ X Y = (∫ Z, _ ∂configLaw g 0) / (1 : ℂ)
        rw [hk]
        exact ⟨integrable_const _, by simp⟩
      · filter_upwards [] with X
        filter_upwards [] with Y
        have hk : (fun Z : Config 0 => sectorKernel σ m 0
            (joinConfig (Nat.zero_le 0) Z X) (joinConfig (Nat.zero_le 0) Z Y)) =
            fun _ => stateKernel σ X Y := by
          funext Z
          simp only [sectorKernel, sectorFactor, Finset.prod_empty,
            Finset.univ_eq_empty, Nat.choose_zero_right, Nat.cast_one,
            Complex.ofReal_one, one_mul, mul_one]
          congr 1 <;> exact Subsingleton.elim _ _
        change Integrable _ _ ∧ stateKernel σ X Y = (∫ Z, _ ∂configLaw g 0) / (1 : ℂ)
        rw [hk]
        exact ⟨integrable_const _, by simp⟩
  · intro j
    exact zero_le_one
  · simp [l]
  · intro j hj
    fin_cases j
    exact ⟨hσ, hσ⟩

end SFLean.Full.W.THW072
