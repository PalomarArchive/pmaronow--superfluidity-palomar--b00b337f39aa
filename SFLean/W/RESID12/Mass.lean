module

public import SFLean.W.RESID12.Coordinates
public import SFLean.W.THW072.SectorWeights

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID12
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW071 SFLean.Full.W.AFD27

theorem weighted_scalar_summable {g : Geometry} {J : ℕ} {r : ℝ} {σ : State g J}
    (hσ : stateValid r univ σ) (A : Scalar g J →L[ℂ] Scalar g J) :
    Summable (fun n => σ.weight n * ‖A (σ.vector n).1‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (hσ.1 n) (sq_nonneg _))
    (f := fun n => ‖A‖ ^ 2 * σ.weight n)
  · intro n
    by_cases hn : 0 < σ.weight n
    · have hb := A.le_opNorm (σ.vector n).1
      rw [(hσ.2.2.1 n hn).2, mul_one] at hb
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hb 2) (hσ.1 n)
    · have hz : σ.weight n = 0 := le_antisymm (le_of_not_gt hn) (hσ.1 n)
      simp only [hz, zero_mul, mul_zero, le_refl]
  · exact hσ.2.1.summable.mul_left _

theorem color_mass {g : Geometry} {J : ℕ} {r : ℝ} {σ : State g J}
    (hσ : stateValid r univ σ) {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (i : ℕ) :
    (∑' n, σ.weight n * ‖(colorJet hm (firstLabels J i) (σ.vector n)).1‖ ^ 2) =
      expect σ (fun X => sectorFactor m i X ^ 2) := by
  have he := (THW023.StateLawStatement_holds g r J univ σ hσ).2
    (fun X => sectorFactor m i X ^ 2)
    ((THW072.sectorFactor_continuous hm i).pow 2).measurable
    ⟨1, fun X => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact THW072.sectorFactor_sq_le_one hm i X⟩
  rw [he.2]
  apply tsum_congr
  intro n
  change σ.weight n * ‖colorMultiplier hm (firstLabels J i) (σ.vector n).1‖ ^ 2 = _
  rw [colorMultiplier_norm_sq]
  simp only [colorFactor_firstLabels]

theorem sector_mass {g : Geometry} {J : ℕ} {r : ℝ} {σ : State g J}
    (hσ : stateValid r univ σ) {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {l : LocalizationData g J}
    (hl : localizationRelation σ m l) (j : Fin (J+1)) :
    (Nat.choose J j.val : ℝ) *
      (∑' n, σ.weight n * ‖(colorJet hm (firstLabels J j.val) (σ.vector n)).1‖ ^ 2) =
        l.weight j := by
  rw [color_mass hσ hm, hl.1 j]

theorem choose_pos {J : ℕ} (j : Fin (J+1)) : 0 < (Nat.choose J j.val : ℝ) := by
  exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j.isLt)

theorem sector_mass_zero {g : Geometry} {J : ℕ} {r : ℝ} {σ : State g J}
    (hσ : stateValid r univ σ) {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {l : LocalizationData g J}
    (hl : localizationRelation σ m l) (j : Fin (J+1)) (hj : l.weight j = 0)
    (n : ℕ) (hn : 0 < σ.weight n) :
    (colorJet hm (firstLabels J j.val) (σ.vector n)).1 = 0 := by
  have hs := weighted_scalar_summable hσ (colorMultiplier hm (firstLabels J j.val))
  have hsum : (∑' n, σ.weight n *
      ‖(colorJet hm (firstLabels J j.val) (σ.vector n)).1‖ ^ 2) = 0 := by
    have he := sector_mass hσ hm hl j
    rw [hj, mul_eq_zero] at he
    exact he.resolve_left (ne_of_gt (choose_pos j))
  have hzero : σ.weight n *
      ‖(colorJet hm (firstLabels J j.val) (σ.vector n)).1‖ ^ 2 = 0 := by
    apply le_antisymm _ (mul_nonneg (hσ.1 n) (sq_nonneg _))
    rw [← hsum]
    exact hs.le_tsum n (fun n _ => mul_nonneg (hσ.1 n) (sq_nonneg _))
  have hnrm := (mul_eq_zero.mp hzero).resolve_left hn.ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnrm)

end SFLean.Full.W.RESID12
