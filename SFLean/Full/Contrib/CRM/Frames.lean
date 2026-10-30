module

public import SFLean.Full.Contrib.CRM.Glue

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CRM
open SFLean.Full.Thermal.Energy

theorem fourier_frames (hlow : ContainerModesStatement) (hmaps : PlaneWaveMapsStatement)
    (hbound : ContainerFrameBoundStatement) (henergy : FrameEnergyStatement)
    (C : ℝ) (hC : 1 ≤ C)
    (hins : ∀ g, geometryValid g → InsertionAt g C) :
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ q : SUPC.Job, parametersValid (energyParameters q) →
      1 ≤ q.alpha → (4*C)*q.alpha^3/(density (energyParameters q))^2 ≤ 1/4 →
      VolumeOrbitalStatement (energyParameters q) →
      SFLean.Full.Fix2.THM1.FourierFrameAtStatementV2 (energyParameters q) (5*C) Cf := by
  obtain ⟨c, hc, hm⟩ := hlow
  refine ⟨8/c, by positivity, ?_⟩
  intro q hp ha hsmall horb
  obtain ⟨w, hw, hwb, hwc⟩ := horb
  have hV : 0 < size (energyParameters q).geometry := hp.1.2
  refine ⟨by positivity, w, hw, hwb, hwc, ?_⟩
  intro j hj hmax
  obtain ⟨L, modes, _hL, hcube, hlat, hcount⟩ := hm _ hp.1
  have hLpos : 0 < L.val := L.property
  have hlatC : SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2
      (energyParameters q).geometry modes := by
    obtain ⟨l, hl, hperiod, hfreq⟩ := hlat
    exact ⟨l, hl, hperiod.symm ▸ hcube, hfreq⟩
  obtain ⟨f, hfm, hf⟩ := hmaps _ hp w hw j hj modes hlatC
  have hlatf : SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2
      (energyParameters q).geometry f.frequencies := hfm ▸ hlatC
  have hlatt : SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2
      (.torus L) f.frequencies := hfm ▸ hlat
  refine ⟨f, 8*L.val^3/size (energyParameters q).geometry, by positivity, ?_, hlatf, hf,
    hbound _ hp _ rfl L hcube w hw hwb j hj f hlatt hf,
    henergy _ hp ha C hC (hins _ hp.1) hsmall w hw hwb hwc j hj hmax f hlatf hf⟩
  rw [hfm]
  convert hcount using 1
  field_simp

end SFLean.Full.Contrib.CRM
