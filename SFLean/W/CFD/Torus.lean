module

public import SFLean.Full.Contrib.CFD.Penalty

@[expose] public section

noncomputable section
namespace SFLean.Full.W.CFD
open SFLean.Full.Contrib

theorem ConfigurationLawStatement_torus_of_common (h : CFD.ConfigurationLawStatement) :
    AFD.ConfigurationLawStatement := fun q J => h (AFD.energy q) J

theorem WeakBasisStatement_torus_of_common (h : CFD.WeakBasisStatement) :
    AFD.WeakBasisStatement := fun _ q hp => h (AFD.energy q) hp

theorem MinmaxIdentificationStatement_torus_of_common
    (h : CFD.MinmaxIdentificationStatement) : AFD.MinmaxIdentificationStatement :=
  fun q _ e => h (AFD.energy q) e

theorem VacuumStatement_torus_of_common (h : CFD.VacuumStatement) :
    AFD.VacuumStatement := fun q => h (AFD.energy q)

theorem GibbsStateStatement_torus_of_common (h : CFD.GibbsStateStatement) :
    AFD.GibbsStateStatement := fun hk q d => h hk (AFD.energy q) d

theorem GibbsEqualityStatement_torus_of_common (h : CFD.GibbsEqualityStatement) :
    AFD.GibbsEqualityStatement := fun q d => h (AFD.energy q) d

theorem GibbsVariationStatement_torus_of_common (h : CFD.GibbsVariationStatement) :
    AFD.GibbsVariationStatement := fun q hp => h (AFD.energy q) hp

theorem FrameTraceStatement_torus_of_common (h : CFD.FrameTraceStatement) :
    AFD.FrameTraceStatement := fun q => h (AFD.energy q)

theorem ColorSpectralStatement_torus_of_common (h : CFD.ColorSpectralStatement) :
    AFD.ColorSpectralStatement := fun hi hd q hp => h hi hd (AFD.energy q) hp

theorem ColorDomainStatement_torus_of_common (h : CFD.ColorDomainStatement) :
    AFD.ColorDomainStatement := fun hk q hp => h hk (AFD.energy q) hp

theorem ColorKineticStatement_torus_of_common (h : CFD.ColorKineticStatement) :
    AFD.ColorKineticStatement := fun q hp => h (AFD.energy q) hp

theorem ColorFieldStatement_torus_of_common (h : CFD.ColorFieldStatement) :
    AFD.ColorFieldStatement := fun q hp => h (AFD.energy q) hp

theorem ColorEntropyStatement_torus_of_common (h : CFD.ColorEntropyStatement) :
    AFD.ColorEntropyStatement := fun hs hi q hp => h hs hi (AFD.energy q) hp

theorem ColorCellRetentionStatement_torus_of_common (h : CFD.ColorCellRetentionStatement) :
    AFD.ColorCellRetentionStatement := fun q hp => h (AFD.energy q) hp

theorem ColorCloseRetentionStatement_torus_of_common (h : CFD.ColorCloseRetentionStatement) :
    AFD.ColorCloseRetentionStatement := fun q b hp => h (AFD.energy q) b hp

theorem SpatialObservablesStatement_torus_of_common (h : CFD.SpatialObservablesStatement) :
    AFD.SpatialObservablesStatement := fun hk q hp => h hk (AFD.energy q) hp

theorem ShellEstimateStatement_torus_of_common (h : CFD.ShellEstimateStatement)
    (hc : CFD.ColorCellRetentionStatement) (hn : CFD.ColorCloseRetentionStatement) :
    AFD.ShellEstimateStatement := by
  intro _ _ Ci Cm Ce hi hm he hmasks hentropy
  obtain ⟨a, B, E, ha, hB, hE, hh⟩ := h hc hn Ci Cm Ce hi hm he hmasks hentropy
  exact ⟨a, B, E, ha, hB, hE, fun q b hp => hh (AFD.energy q) b hp⟩

theorem FieldGibbsLawStatement_torus_of_common (h : CFD.FieldGibbsLawStatement) :
    AFD.FieldGibbsLawStatement := by
  intro hconfig hrows hconv hFK _ q hp d hd h0 hheat hg
  exact h (AFD.energy q) hp d hd h0 hheat hg
    (hrows hFK q hp d hd hheat) (hconv hFK q hp) (hconfig q)

end SFLean.Full.W.CFD
