module

public import SFLean.Full.Contrib.DEDUP17.Readout
public import SFLean.W.AFD28.Field

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP17
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem ColorPositionMarginalsStatement_of_kernel_position
    (h : SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement) :
    SFLean.Full.Contrib.DEDUP17.ColorPositionMarginalsStatement := by
  intro p _hp J O m σ l hm hσ hl hv j hj
  have hjJ : j.val ≤ J := Nat.le_of_lt_succ j.isLt
  have hc : 0 < (Nat.choose J j.val : ℝ) := by exact_mod_cast Nat.choose_pos hjJ
  constructor
  · exact h p.geometry J j.val (J-j.val) (AFD28.joinEquiv hjJ)
      (AFD28.joinEquiv_preserving p.geometry hjJ) σ (l.inside j)
      (sectorFactor m j.val) (Nat.choose J j.val) (l.weight j)
      (AFD28.stateValid_spectral hσ) (AFD28.stateValid_spectral (hv.2.2 j hj).1)
      (AFD28.sectorFactor_measurable hm j.val) ⟨1, AFD28.sectorFactor_abs_le_one hm j.val⟩
      hc hj (hl.2 j hj).1
  · let e : Config (J-j.val) × Config j.val ≃ᵐ Config J :=
      MeasurableEquiv.prodComm.trans (AFD28.joinEquiv hjJ)
    have := THW008.configLaw_sigmaFinite p.geometry j.val
    have := THW008.configLaw_sigmaFinite p.geometry (J-j.val)
    have he : MeasurePreserving e
        ((configLaw p.geometry (J-j.val)).prod (configLaw p.geometry j.val))
        (configLaw p.geometry J) :=
      (AFD28.joinEquiv_preserving p.geometry hjJ).comp Measure.measurePreserving_swap
    exact h p.geometry J (J-j.val) j.val e he σ (l.outside j)
      (sectorFactor m j.val) (Nat.choose J j.val) (l.weight j)
      (AFD28.stateValid_spectral hσ) (AFD28.stateValid_spectral (hv.2.2 j hj).2.2.2.1)
      (AFD28.sectorFactor_measurable hm j.val) ⟨1, AFD28.sectorFactor_abs_le_one hm j.val⟩
      hc hj (hl.2 j hj).2

theorem sector_field_balance_of_position
    (h : SFLean.Full.Contrib.DEDUP17.ColorPositionMarginalsStatement)
    {p : Parameters} (hp : parametersValid p) {J : ℕ} {O : Set Point} {m : Masks}
    (σ : State p.geometry J) (l : LocalizationData p.geometry J)
    (hm : masksValid p.geometry O m) (hσ : stateValid (radius p) univ σ)
    (hl : localizationRelation σ m l) (hv : localizationValid p O l)
    (j : Fin (J+1)) {W : Point → ℝ} (hW : boundedField W) :
    l.weight j * (expect (l.inside j) (particleSum W) +
      expect (l.outside j) (particleSum W)) =
      (Nat.choose J j.val : ℝ) * expect σ
        (fun X => sectorFactor m j.val X ^ 2 * particleSum W X) := by
  by_cases hj : 0 < l.weight j
  · have hjJ : j.val ≤ J := Nat.le_of_lt_succ j.isLt
    have hc : 0 ≤ (Nat.choose J j.val : ℝ) := by positivity
    obtain ⟨hin, hout⟩ := h p hp J O m σ l hm hσ hl hv j hj
    have hi := AFD28.weighted_map_expect (AFD28.joinEquiv hjJ) σ (l.inside j)
      (sectorFactor m j.val) (AFD28.sectorFactor_measurable hm j.val) hc hj.le hin
      (particleSum W) (Finset.measurable_sum _ fun i _ =>
        hW.1.comp (measurable_pi_apply i))
    let e : Config (J-j.val) × Config j.val ≃ᵐ Config J :=
      MeasurableEquiv.prodComm.trans (AFD28.joinEquiv hjJ)
    have ho := AFD28.weighted_map_expect e σ (l.outside j)
      (sectorFactor m j.val) (AFD28.sectorFactor_measurable hm j.val) hc hj.le hout
      (particleSum W) (Finset.measurable_sum _ fun i _ =>
        hW.1.comp (measurable_pi_apply i))
    rw [mul_add, hi, ho, ← mul_add]
    exact congrArg ((Nat.choose J j.val : ℝ) * ·)
      (AFD28.sector_field_parts hm σ hσ hjJ hW)
  · have hz : l.weight j = 0 := le_antisymm (not_lt.mp hj) (hv.1 j)
    rw [hz, zero_mul, AFD28.sector_field_zero hm σ hσ l hl j hz W]

theorem color_field_balance_of_position
    (h : SFLean.Full.Contrib.DEDUP17.ColorPositionMarginalsStatement)
    {p : Parameters} (hp : parametersValid p) {J : ℕ} {O : Set Point} {m : Masks}
    (σ : State p.geometry J) (l : LocalizationData p.geometry J)
    (hm : masksValid p.geometry O m) (hσ : stateValid (radius p) univ σ)
    (hl : localizationRelation σ m l) (hv : localizationValid p O l)
    {W : Point → ℝ} (hW : boundedField W) :
    expect σ (particleSum W) =
      ∑ j, l.weight j * (expect (l.inside j) (particleSum W) +
        expect (l.outside j) (particleSum W)) := by
  rw [← AFD28.sector_field_partition hm σ hσ hW]
  exact Finset.sum_congr rfl fun j _ =>
    (sector_field_balance_of_position h hp σ l hm hσ hl hv j hW).symm

end SFLean.Full.W.DEDUP17
