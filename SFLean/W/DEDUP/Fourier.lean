module

public import SFLean.Full.Contrib.DEDUP.Fourier
public import SFLean.W.THW009.ContainerRestriction

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.DEDUP
open SFLean.Full.Contrib
open SFLean.Full.Thermal.Energy

theorem exists_fourierBox (g : Geometry) (hg : geometryValid g) :
    ∃ l, DEDUP.FourierBox g l := by
  cases g with
  | torus L => exact ⟨L.val, L.property, rfl⟩
  | container U =>
    obtain ⟨c, l, hl, hsub⟩ :=
      SFLean.Full.W.THW009.bounded_subset_cube U hg.1.2.1
    exact ⟨l, hl, c, hsub⟩

theorem lowMode_of_box {g : Geometry} {l : ℝ} {modes : Finset Point}
    (hb : DEDUP.FourierBox g l) (hm : DEDUP.LatticeAt l modes) :
    SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2 g modes :=
  ⟨l, hb.1, hb.2, hm⟩

theorem frameBound_mono {p : Parameters} {j : ℕ} {f : FrameData p.geometry j}
    {C D : ℝ} (hCD : C ≤ D) (h : FrameBoundStatement p j f C) :
    FrameBoundStatement p j f D := by
  intro u
  exact (h u).trans (mul_le_mul_of_nonneg_right hCD (sq_nonneg _))

theorem torusOrbital_bounds (q : SUPT.Job) (hp : parametersValid (ARM.energyParameters q)) :
    (SFLean.Full.W.THW051.torusOrbital (SUPT.length q)).bound ≤
        2/size (ARM.energyParameters q).geometry ∧
      (SFLean.Full.W.THW051.torusOrbital (SUPT.length q)).cost ≤ 1 := by
  constructor
  · change (size (.torus (SUPT.length q)))⁻¹ ≤ 2/size (.torus (SUPT.length q))
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hp.1.2.le
  · norm_num [SFLean.Full.W.THW051.torusOrbital]

theorem LowModesStatement_of_common (h : DEDUP.LowModesStatement) :
    ARM.LowModesStatement := by
  obtain ⟨c, hc, hm⟩ := h
  refine ⟨c, hc, ?_⟩
  intro L _
  obtain ⟨modes, hlat, hcount⟩ := hm L.val L.property
  exact ⟨modes, ⟨L.val, L.property, rfl, hlat⟩, hcount⟩

theorem PlaneWaveMapsStatement_of_common (h : DEDUP.PlaneWaveMapsStatement) :
    ARM.PlaneWaveMapsStatement := by
  intro q hp j hj modes hlat
  have hw := SFLean.Full.W.THW051.torusOrbital_valid (SUPT.length q)
  obtain ⟨hb, he⟩ := torusOrbital_bounds q hp
  exact h (ARM.energyParameters q) hp j hj modes hlat _ hw hb he

theorem PlaneWaveBoundStatement_of_common (h : DEDUP.PlaneWaveBoundStatement) :
    ARM.PlaneWaveBoundStatement := by
  intro q hp j hj f hlat hplane
  obtain ⟨l, hl, hL, hm⟩ := hlat
  have hw := SFLean.Full.W.THW051.torusOrbital_valid (SUPT.length q)
  obtain ⟨hb, he⟩ := torusOrbital_bounds q hp
  have hf := h (ARM.energyParameters q) hp j hj l ⟨hl, hL⟩ f hm _ hw hb he hplane
  have hval : 8*l^3/size (ARM.energyParameters q).geometry = 8 := by
    change l = (SUPT.length q).val at hL
    rw [hL]
    dsimp [ARM.energyParameters, size]
    field_simp [ne_of_gt (SUPT.length q).property]
  rw [hval] at hf
  exact frameBound_mono (by norm_num) hf

theorem FourierFrameStatement_of_common (hm : DEDUP.LowModesStatement)
    (hmap : DEDUP.PlaneWaveMapsStatement) (hb : DEDUP.PlaneWaveBoundStatement) :
    AFD.FourierFrameStatement := by
  intro hn he
  obtain ⟨C, hC, hmass, hgrad, hins⟩ := hn
  have hconstants : SFLean.Full.Fix2.THM1.InsertionConstantsAtStatementV2 C :=
    ⟨hC, hmass, hgrad, hins⟩
  obtain ⟨c, hc, hmodes⟩ := hm
  have hdiv : 4*C/4 = C := by ring
  refine ⟨4*C, 5*C, 8/c, by linarith, by linarith, by positivity,
    ?_, ?_, ?_⟩
  · simpa only [hdiv] using hconstants
  · rw [hdiv]
  · intro p hreg
    have hp := hreg.1
    obtain ⟨w, hw, hwb, hwc⟩ := hreg.2.2.2.2
    obtain ⟨l, hbox⟩ := exists_fourierBox p.geometry hp.1
    obtain ⟨modes, hlat, hcount⟩ := hmodes l hbox.1
    have hlat' := lowMode_of_box hbox hlat
    refine ⟨by positivity, w, hw, hwb, hwc, ?_⟩
    intro j hj hmax
    obtain ⟨f, hfm, hplane⟩ := hmap p hp j hj modes hlat' w hw hwb hwc
    have hlatf : DEDUP.LatticeAt l f.frequencies := by simpa [hfm] using hlat
    have hlow := lowMode_of_box hbox hlatf
    refine ⟨f, 8*l^3/size p.geometry,
      div_pos (mul_pos (by norm_num) (pow_pos hbox.1 3)) hp.1.2, ?_, hlow, hplane,
      hb p hp j hj l hbox f hlatf w hw hwb hwc hplane,
      he p j f w C (5*C) hreg hconstants hw hwb hwc hj hmax le_rfl hlow hplane⟩
    rw [hfm]
    calc
      size p.geometry * (8*l^3/size p.geometry) / (8/c) = c*l^3 := by
        field_simp [ne_of_gt hp.1.2, ne_of_gt hc]
      _ ≤ _ := hcount

end SFLean.Full.W.DEDUP
