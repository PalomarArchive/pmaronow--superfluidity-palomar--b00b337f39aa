module

public import SFLean.W.RESID01.GrandTrace
public import SFLean.W.RESID01.FreeDomain
public import SFLean.W.RESID01.Compression
public import SFLean.W.RESID.HeatCompression

@[expose] public section

noncomputable section
open scoped BigOperators

namespace SFLean.Full.W.RESID01
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID01

theorem BosonicHeatCompressionStatement_of_spectralExpansion
    (h : BoseSpectralExpansionStatement) :
    SFLean.Full.Contrib.ACAL19.BosonicHeatCompressionStatement := by
  intro a ha g hg r j hj O hO hvol T hT hfinite hsum I v hv ho s
  obtain ⟨b, hb, hform⟩ := h a ha g hg O hO hvol j hj
  have hspec (i : I) := hform (v i) (hardCore_subset_free g r j O true (hv i))
  have hcanonical := canonical_heat_bound hg ha.le hT j hfinite hsum
  have heq (x : ℝ) : -(T⁻¹) * x = -x / T := by ring
  have hheat : Summable (fun n : Occupation g O a j =>
      Real.exp (-(T⁻¹) * occupationEnergy n)) := by
    simpa only [heq] using hcanonical.1
  have hcomp := rayleigh_heat_compression b hb.norm_eq_one occupationEnergy
    (fun i => (v i).1) ho (fun i => a * kinetic (v i)) T⁻¹ (inv_nonneg.mpr hT.le)
    hheat (fun i => by simpa only [ho.norm_eq_one i, one_pow] using (hspec i).1)
    (fun i => (hspec i).2.1) (fun i => (hspec i).2.2) s
  simpa only [heq, neg_mul] using hcomp.trans (by
    simpa only [heq] using hcanonical.2)

theorem PositiveBoseFamilyTraceStatement_of_spectralExpansion
    (h : BoseSpectralExpansionStatement) :
    SFLean.Full.Contrib.AFD12.PositiveBoseFamilyTraceStatement :=
  SFLean.Full.W.RESID.PositiveBoseFamilyTraceStatement_of_BosonicHeatCompressionStatement
    (BosonicHeatCompressionStatement_of_spectralExpansion h)

theorem BoseFamilyTraceStatement_of_spectralExpansion
    (h : BoseSpectralExpansionStatement) : SFLean.Full.Contrib.AFD12.BoseFamilyTraceStatement :=
  SFLean.Full.W.RESID.BoseFamilyTraceStatement_of_BosonicHeatCompressionStatement
    (BosonicHeatCompressionStatement_of_spectralExpansion h)

end SFLean.Full.W.RESID01
