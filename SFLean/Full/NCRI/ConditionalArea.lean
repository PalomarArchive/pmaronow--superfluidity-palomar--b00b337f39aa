module

public import SFLean.Full.NCRI.GainNodes

@[expose] public section

/-! The exact conditional numerator/denominator argument of Lemma 11.5. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

theorem conditional_area (hBridge : BridgeL1Statement) : ConditionalAreaStatement := by
  intro δ y z zminus ν hz hdist hdom hfin hmass
  have hνpos : 0 < (ν univ).toReal := lt_of_lt_of_le (by positivity) hmass
  have hνzero : ν univ ≠ 0 := by intro he; simp [he] at hνpos
  have hB := hBridge δ y (z-y) 40 (by norm_num) (by simpa [dist_eq_norm, norm_sub_rev] using hdist)
  simp only [add_sub_cancel] at hB
  have hIν : Integrable (fun w => |bridgeArea y w|) ν := hB.1.mono_measure hdom
  have hInt := integral_mono_measure hdom (Eventually.of_forall (fun w => abs_nonneg (bridgeArea y w))) hB.1
  have hNorm : IsProbabilityMeasure (normalize ν) := by
    refine ⟨?_⟩
    change (ν univ)⁻¹*ν univ = 1
    exact ENNReal.inv_mul_cancel hνzero hfin
  have hINorm : Integrable (fun w => |bridgeArea y w|) (normalize ν) :=
    hIν.smul_measure (ENNReal.inv_ne_top.mpr hνzero)
  have hδ : 0 < δ.val := δ.property
  have hM : 0 ≤ bridgeMoment δ.val 40 := by unfold bridgeMoment; positivity
  refine ⟨hNorm, hINorm, ?_⟩
  rw [normalize, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  calc
    ((ν univ).toReal)⁻¹*(∫ w, |bridgeArea y w| ∂ν)
        = (∫ w, |bridgeArea y w| ∂ν)/(ν univ).toReal := by ring
    _ ≤ bridgeMoment δ.val 40/(ν univ).toReal :=
      div_le_div_of_nonneg_right (hInt.trans hB.2) hνpos.le
    _ ≤ bridgeMoment δ.val 40/(zminus/2) :=
      div_le_div_of_nonneg_left hM (by positivity) hmass
    _ = conditionalAreaConstant δ.val zminus := by unfold conditionalAreaConstant; ring

end SFLean.Full.NCRI
