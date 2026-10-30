module

public import SFLean.Full.Contrib.CRM.Cube

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CRM
open SFLean.Full.Thermal.Energy

theorem WeakBasisStatement_to_torus (h : WeakBasisStatement) : ARM.TorusWeakBasisStatement :=
  fun q hp => h (ARM.energyParameters q) hp

theorem HeatComparisonStatement_to_torus (h : HeatComparisonStatement) :
    ARM.TorusHeatComparisonStatement := by
  obtain ⟨C, hc, hh⟩ := h
  exact ⟨C, hc, fun q hp => hh (ARM.energyParameters q) hp.1 hp.2.2.2.1⟩

theorem DistinguishedBasisStatement_to_torus (h : DistinguishedBasisStatement) :
    ARM.DistinguishedBasisStatement := fun _q hp n hn => h _ hp n hn

theorem DistinguishedMinmaxStatement_to_torus (h : DistinguishedMinmaxStatement) :
    ARM.DistinguishedMinmaxStatement := fun _q hp n E v hv => h _ hp n E v hv

theorem DistinguishedExpansionStatement_to_torus (h : DistinguishedExpansionStatement) :
    ARM.DistinguishedExpansionStatement := fun _q hp n E v hv => h _ hp n E v hv

theorem FrameTraceStatement_to_torus (h : FrameTraceStatement) : ARM.FrameTraceStatement := by
  intro hex hm q hp hb hh n E v hv
  exact h _ hp hb hh n E v hv (hm q hp n E v hv) (hex q hp n E v hv)

theorem CutoffMassStatement_to_torus (h : CutoffMassStatement) : ARM.CutoffMassStatement := by
  obtain ⟨C, hc, hm⟩ := h
  exact ⟨C, hc, fun L hL => hm (.torus L) hL⟩

theorem InsertionDomainStatement_to_torus (h : InsertionDomainStatement) :
    ARM.InsertionDomainStatement := fun L hL => h (.torus L) hL

theorem NormalizationGradientStatement_to_torus (h : NormalizationGradientStatement) :
    ARM.NormalizationGradientStatement := by
  obtain ⟨c, _hc, hg⟩ := h
  intro C0 hC hm
  exact ⟨max C0 c, le_max_left _ _, fun L hL => hg C0 hC (.torus L) hL (hm L hL)⟩

theorem NormalizedInsertionStatement_to_torus (h : NormalizedInsertionStatement) :
    ARM.NormalizedInsertionStatement := by
  intro hd C hC hm hg L hL
  exact h (.torus L) hL (hd L hL) C hC (hm L hL) (hg L hL)

theorem mass_to_torus (C : ℝ) (h : SFLean.Full.Thermal.Energy.CutoffMassStatement C) :
    ARM.TorusMassAt C := fun L hL => h (.torus L) hL

theorem gradient_to_torus (C : ℝ)
    (h : SFLean.Full.Thermal.Energy.NormalizationGradientStatement C) :
    ARM.TorusGradientAt C := fun L hL => h (.torus L) hL

theorem insertion_to_torus (C : ℝ)
    (h : SFLean.Full.Thermal.Energy.NormalizedInsertionStatement C) :
    ARM.TorusInsertionAt C := fun L hL => h (.torus L) hL

theorem PlaneWaveMapsStatement_to_torus (h : PlaneWaveMapsStatement) :
    ARM.PlaneWaveMapsStatement := by
  intro q hp j hj modes hlat
  exact h _ hp _ (SFLean.Full.W.THW051.torusOrbital_valid _) j hj modes hlat

theorem torus_volume_orbital (q : SUPT.Job) (hp : parametersValid (ARM.energyParameters q)) :
    VolumeOrbitalStatement (ARM.energyParameters q) := by
  refine ⟨SFLean.Full.W.THW051.torusOrbital (SUPT.length q),
    SFLean.Full.W.THW051.torusOrbital_valid _, ?_, by norm_num [SFLean.Full.W.THW051.torusOrbital]⟩
  change (size (.torus (SUPT.length q)))⁻¹ ≤ 2/size (.torus (SUPT.length q))
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by norm_num) hp.1.2.le

theorem NonzeroSectorsStatement_to_torus (h : NonzeroSectorsStatement) :
    ARM.NonzeroSectorsStatement := by
  intro q hp ha C hC hi hsmall
  exact h _ hp ha C hC (hi _ hp.1) hsmall (torus_volume_orbital q hp)

theorem FrameEnergyStatement_to_torus (h : FrameEnergyStatement) : ARM.FrameEnergyStatement := by
  intro q hp ha C hC hi hsmall j hj hmax f hlat hf
  have hwb : (SFLean.Full.W.THW051.torusOrbital (SUPT.length q)).bound ≤
      2/size (ARM.energyParameters q).geometry := by
    change (size (.torus (SUPT.length q)))⁻¹ ≤ 2/size (.torus (SUPT.length q))
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hp.1.2.le
  have hwc : (SFLean.Full.W.THW051.torusOrbital (SUPT.length q)).cost ≤ 1 := by
    norm_num [SFLean.Full.W.THW051.torusOrbital]
  exact h _ hp ha C hC (hi _ hp.1) hsmall _
    (SFLean.Full.W.THW051.torusOrbital_valid _) hwb hwc j hj hmax f hlat hf

theorem CubeFrameBoundStatement_to_torus (h : CubeFrameBoundStatement) :
    ARM.PlaneWaveBoundStatement := by
  intro q hp j hj f hlat hf
  have hb : (SFLean.Full.W.THW051.torusOrbital (SUPT.length q)).bound ≤
      2/size (ARM.energyParameters q).geometry := by
    change (size (.torus (SUPT.length q)))⁻¹ ≤ 2/size (.torus (SUPT.length q))
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hp.1.2.le
  have hbound := h _ hp (SUPT.length q) rfl _
    (SFLean.Full.W.THW051.torusOrbital_valid _) hb j hj f hlat hf
  have hc : 8*(SUPT.length q).val^3/size (ARM.energyParameters q).geometry = 8 := by
    change 8*(SUPT.length q).val^3/(SUPT.length q).val^3 = 8
    field_simp [(SUPT.length q).property.ne']
  rw [hc] at hbound
  intro u
  exact (hbound u).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem PermutationSubsumStatement_to_torus (h : PermutationSubsumStatement) :
    ARM.PermutationSubsumStatement := fun q n => h (ARM.energyParameters q) n

theorem FieldWeightComparisonStatement_to_torus (h : FieldWeightComparisonStatement) :
    ARM.FieldWeightComparisonStatement := fun q _hp => h (SUPT.native q) q.T.property

end SFLean.Full.Contrib.CRM
