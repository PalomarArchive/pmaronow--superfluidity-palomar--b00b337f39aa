module

public import SFLean.Full.Contrib.DEDUP.Insertion

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.DEDUP
open SFLean.Full.Contrib
open SFLean.Full.Thermal.Energy

theorem massAt_mono {g : Geometry} {C0 C : ℝ} (hC : C0 ≤ C)
    (h : DEDUP.MassAt g C0) : DEDUP.MassAt g C := by
  intro r w hr hw j k hsmall X hX
  apply h r w hr hw j k _ X hX
  apply le_trans _ hsmall
  have hb : 0 ≤ w.bound := hw.2.2.2.2.1
  have hk : 0 ≤ k := (Nat.cast_nonneg _).trans hX
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hb) hk)
    (pow_nonneg hr.le 3)

theorem CutoffMassStatement_of_common (h : DEDUP.CutoffMassStatement) :
    ARM.CutoffMassStatement := by
  obtain ⟨C, hC, hm⟩ := h
  exact ⟨C, hC, fun L hL => hm (.torus L) hL⟩

theorem NormalizationGradientStatement_of_common
    (h : DEDUP.NormalizationGradientStatement) : ARM.NormalizationGradientStatement := by
  intro C0 hC0 hm
  obtain ⟨C, hC, hg⟩ := h C0 hC0
  exact ⟨C, hC, fun L hL => hg (.torus L) hL (hm L hL)⟩

theorem InsertionDomainStatement_of_common (h : DEDUP.InsertionDomainStatement) :
    ARM.InsertionDomainStatement := fun L hL => h (.torus L) hL

theorem NormalizedInsertionStatement_of_common
    (h : DEDUP.NormalizedInsertionAssemblyStatement) : ARM.NormalizedInsertionStatement := by
  intro hd C hC hm hg L hL
  exact h (.torus L) hL C hC (hm L hL) (hg L hL) (hd L hL)

theorem afd_NormalizedInsertionStatement_of_common
    (hm : DEDUP.CutoffMassStatement) (hg : DEDUP.NormalizationGradientStatement)
    (hd : DEDUP.InsertionDomainStatement) (hi : DEDUP.NormalizedInsertionAssemblyStatement) :
    AFD.NormalizedInsertionStatement := by
  obtain ⟨C0, hC0, hmass⟩ := hm
  obtain ⟨C, hC, hgrad⟩ := hg C0 hC0
  have hC1 : 1 ≤ C := hC0.trans hC
  have hmC : Thermal.Energy.CutoffMassStatement C :=
    fun g hvalid => massAt_mono hC (hmass g hvalid)
  have hgC : Thermal.Energy.NormalizationGradientStatement C :=
    fun g hvalid => hgrad g hvalid (hmass g hvalid)
  exact ⟨C, hC1, hmC, hgC, fun g hvalid =>
    hi g hvalid C hC1 (hmC g hvalid) (hgC g hvalid) (hd g hvalid)⟩

theorem FrameEnergyStatement_of_common (h : DEDUP.FrameEnergyStatement) :
    AFD.FrameEnergyStatement := by
  intro p j f w C Cins hreg hc hw hb he hj hmax hcost hlat hplane
  exact h p j f w C Cins hreg hc.1 (hc.2.2.2 p.geometry hreg.1.1)
    hw hb he hj hmax hcost hlat hplane

theorem arm_FrameEnergyStatement_of_common (h : DEDUP.FrameEnergyStatement) :
    ARM.FrameEnergyStatement := by
  intro q hp ha C hC hi hsmall j hj hmax f hlat hplane
  have hw := SFLean.Full.W.THW051.torusOrbital_valid (SUPT.length q)
  have hb : (SFLean.Full.W.THW051.torusOrbital (SUPT.length q)).bound ≤
      2/size (ARM.energyParameters q).geometry := by
    change (size (.torus (SUPT.length q)))⁻¹ ≤ 2/size (.torus (SUPT.length q))
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hp.1.2.le
  have he : (SFLean.Full.W.THW051.torusOrbital (SUPT.length q)).cost ≤ 1 := by
    norm_num [SFLean.Full.W.THW051.torusOrbital]
  exact h (ARM.energyParameters q) j f _ C (5*C)
    ⟨hp, ha, by linarith, hsmall, _, hw, hb, he⟩ hC
    (hi (SUPT.length q) hp.1) hw hb he hj hmax le_rfl hlat hplane

end SFLean.Full.W.DEDUP
