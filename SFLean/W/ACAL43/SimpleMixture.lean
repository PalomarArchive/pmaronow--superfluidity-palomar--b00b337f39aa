module

public import SFLean.W.ACAL43.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.W.ACAL43
open SFLean.Full.Entropy
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.ACAL43

theorem SimpleMixtureStatement_of_residuals
    (hcells : PositionCellOperatorsStatement)
    (htherm : CoordinateThermodynamicsStatement) :
    SFLean.Full.Contrib.ACAL.SimpleMixtureStatement := by
  intro hdpi p d hp hd hhalf G hG hsym hf _ τ hτ hk hs hcomp
  let := certified_equilibrium_probability p d hd
  obtain ⟨k, a, ha, harange⟩ := finiteProfile_values G hf
  have hcover : range G ⊆ range a := harange.symm.subset
  have hq := profileMass_probability (equilibriumLaw p d) hG a ha hcover
  have hm := (finiteProfile_moment (equilibriumLaw p d) hG a ha hcover).2
  have hmoment : 0 < tiltMoment p d G := by
    rw [tiltMoment, hm]
    exact finiteMoment_pos hq
  refine ⟨(integral_finiteProfile (equilibriumLaw p d) hG a ha hcover
    (fun t => t * Real.exp (2 * t))).1, hmoment, ?_⟩
  obtain ⟨r, hr, hb, hrep⟩ := CoordinateSpectralPairStatement_holds p d hp hd τ hτ
  obtain ⟨T, hT, _, hfirst, hsecond⟩ :=
    hcells p d hp hd hhalf G hG hsym k a ha harange τ hτ hcomp r hr hrep
  have hbound := hdpi k T hT (finiteTilt (profileMass (equilibriumLaw p d) G a) a)
    (profileMass (equilibriumLaw p d) G a) (finiteTilt_compatible hq) r hr hfirst hsecond
  rw [finiteTilt_classicalRelative hq,
    represented_gibbs_gap htherm p d hp hd τ hτ hk hs r hr hb hrep] at hbound
  have hreal := (ENNReal.ofReal_le_ofReal_iff (finiteCost_nonneg hq)).mp hbound
  have hcost := finiteProfile_cost (equilibriumLaw p d) hG a ha hcover
  change finiteCost (profileMass (equilibriumLaw p d) G a) a =
    2 * classicalTiltMean p d G - Real.log (tiltMoment p d G) at hcost
  rw [hcost] at hreal
  exact (div_le_iff₀ hp.2.2.2.1).mp hreal |>.trans_eq (mul_comm _ _)

end SFLean.Full.W.ACAL43
