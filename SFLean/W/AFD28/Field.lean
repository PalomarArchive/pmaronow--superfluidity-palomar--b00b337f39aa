module

public import SFLean.Full.Contrib.AFD.Localization
public import SFLean.W.AFD28.MarginalLaws

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD28
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem sector_field_zero {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) (σ : State g J)
    (hσ : stateValid r univ σ) (l : LocalizationData g J)
    (hl : localizationRelation σ m l) (j : Fin (J+1)) (hj : l.weight j = 0)
    (W : Point → ℝ) :
    (Nat.choose J j.val : ℝ) * expect σ
      (fun X => sectorFactor m j.val X ^ 2 * particleSum W X) = 0 := by
  have hc : (Nat.choose J j.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne'
  have hi : Integrable (fun X => sectorFactor m j.val X ^ 2) (positionLaw σ) := by
    simpa only [THW063.sectorFactor_sq] using
      THW063.subsetMask_integrable hm σ hσ
        (Finset.univ.filter (fun i : Fin J => i.val < j.val))
  have he : expect σ (fun X => sectorFactor m j.val X ^ 2) = 0 := by
    have hz := (hl.1 j).symm.trans hj
    exact (mul_eq_zero.mp hz).resolve_left hc
  have hae : (fun X => sectorFactor m j.val X ^ 2) =ᵐ[positionLaw σ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hi).mp he
  have hz : expect σ (fun X => sectorFactor m j.val X ^ 2 * particleSum W X) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hae] with X hX
    simp only [Pi.zero_apply] at hX
    simp only [hX, zero_mul, Pi.zero_apply]
  rw [hz, mul_zero]

theorem sector_subfield_integrable {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) (σ : State g J)
    (hσ : stateValid r univ σ) (j : ℕ) {W : Point → ℝ} (hW : boundedField W)
    (F : Config J → ℝ) (hF : Measurable F)
    (hF0 : ∀ X, 0 ≤ F X) (hFle : ∀ X, F X ≤ particleSum W X) :
    Integrable (fun X => sectorFactor m j X ^ 2 * F X) (positionLaw σ) := by
  apply (sector_field_integrable hm σ hσ j hW).mono'
    (((sectorFactor_measurable hm j).pow_const 2).mul hF).aestronglyMeasurable
  exact ae_of_all _ fun X => by
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hF0 X))]
    exact mul_le_mul_of_nonneg_left (hFle X) (sq_nonneg _)

theorem sector_field_parts {g : Geometry} {J n : ℕ} {r : ℝ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) (σ : State g J)
    (hσ : stateValid r univ σ) (hn : n ≤ J) {W : Point → ℝ} (hW : boundedField W) :
    expect σ (fun X => sectorFactor m n X ^ 2 * particleSum W (firstConfig hn X)) +
      expect σ (fun X => sectorFactor m n X ^ 2 * particleSum W (lastConfig hn X)) =
      expect σ (fun X => sectorFactor m n X ^ 2 * particleSum W X) := by
  have hi0 (X : Config J) : 0 ≤ particleSum W (firstConfig hn X) :=
    Finset.sum_nonneg fun i _ => (hW.2.choose_spec.2 _).1
  have ho0 (X : Config J) : 0 ≤ particleSum W (lastConfig hn X) :=
    Finset.sum_nonneg fun i _ => (hW.2.choose_spec.2 _).1
  have hi : Integrable (fun X => sectorFactor m n X ^ 2 *
      particleSum W (firstConfig hn X)) (positionLaw σ) := by
    refine sector_subfield_integrable hm σ hσ n hW
      (fun X => particleSum W (firstConfig hn X)) ?_ hi0 ?_
    · exact Finset.measurable_sum _ fun i _ =>
        hW.1.comp (measurable_pi_apply (Fin.castLE hn i))
    · intro X
      linarith [particleSum_parts hn W X, ho0 X]
  have ho : Integrable (fun X => sectorFactor m n X ^ 2 *
      particleSum W (lastConfig hn X)) (positionLaw σ) := by
    refine sector_subfield_integrable hm σ hσ n hW
      (fun X => particleSum W (lastConfig hn X)) ?_ ho0 ?_
    · exact Finset.measurable_sum _ fun i _ =>
        hW.1.comp (measurable_pi_apply (⟨n+i.val, by omega⟩ : Fin J))
    · intro X
      linarith [particleSum_parts hn W X, hi0 X]
  rw [expect, expect, ← integral_add hi ho]
  apply integral_congr_ae
  exact ae_of_all _ fun X => by
    dsimp only
    rw [← mul_add, particleSum_parts]

theorem sector_field_balance_of_kernel_position
    (h : SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement)
    (p : Parameters) {J : ℕ} {O : Set Point} {m : Masks} (σ : State p.geometry J)
    (l : LocalizationData p.geometry J) (hm : masksValid p.geometry O m)
    (hσ : stateValid (radius p) univ σ) (hl : localizationRelation σ m l)
    (hv : localizationValid p O l) (j : Fin (J+1))
    {W : Point → ℝ} (hW : boundedField W) :
    l.weight j * (expect (l.inside j) (particleSum W) +
      expect (l.outside j) (particleSum W)) =
      (Nat.choose J j.val : ℝ) * expect σ
        (fun X => sectorFactor m j.val X ^ 2 * particleSum W X) := by
  by_cases hj : 0 < l.weight j
  · rw [mul_add, inside_field_of_kernel_position h p σ l hm hσ hl hv j hj hW,
      outside_field_of_kernel_position h p σ l hm hσ hl hv j hj hW, ← mul_add,
      sector_field_parts hm σ hσ (Nat.le_of_lt_succ j.isLt) hW]
  · have hz : l.weight j = 0 := le_antisymm (not_lt.mp hj) (hv.1 j)
    rw [hz, zero_mul, sector_field_zero hm σ hσ l hl j hz W]

theorem ColorFieldStatement_of_residual
    (h : SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement) :
    SFLean.Full.Contrib.AFD.ColorFieldStatement := by
  intro q _hp J O m σ l hm hσ _hk hl hv W hW
  rw [← sector_field_partition hm σ hσ hW]
  apply Finset.sum_congr rfl
  intro j _
  exact (sector_field_balance_of_kernel_position h _ σ l hm hσ hl hv j hW).symm

end SFLean.Full.W.AFD28
