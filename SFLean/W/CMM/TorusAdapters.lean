module

public import SFLean.Full.Contrib.CMM.TraceLeaves
public import SFLean.W.AMM.Easy

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CMM
open SFLean.Full.Contrib

/-- Both maps have the same carriers; this only changes the record wrapper. -/
def torusMaps (a : AMM.Application) (M : AMM.ColorMaps a) : CMM.ColorMaps a.pathJob :=
  ⟨M.labelled, M.V, M.U, M.A⟩

theorem OriginalSpectrumStatement_to_torus
    (hFK : BHYP.FeynmanKacStatement) (h : CMM.OriginalSpectrumStatement) :
    AMM.OriginalSpectrumStatement := by
  intro _ a ha
  exact h hFK a.pathJob ha.2.2

theorem SectorSpectrumStatement_to_torus (h : CMM.SectorSpectrumStatement) :
    AMM.SectorSpectrumStatement := by
  intro a ha
  exact h a.pathJob ha.2.2

theorem SectorFKDictionaryStatement_to_torus
    (hFK : BHYP.FeynmanKacStatement) (h : CMM.SectorFKDictionaryStatement) :
    AMM.SectorFKDictionaryStatement := by
  intro _ a ha
  exact h hFK a.pathJob ha.2.2

theorem OriginalTraceDictionaryStatement_to_torus (h : CMM.OriginalTraceDictionaryStatement) :
    AMM.OriginalTraceDictionaryStatement := by
  intro _ a ha
  exact h a.pathJob ha.2.2

theorem ColorMapsStatement_to_torus (h : CMM.ColorMapsStatement) : AMM.ColorMapsStatement := by
  intro a ha
  obtain ⟨M, hM⟩ := h a.pathJob ha.2.2
  exact ⟨⟨M.labelled, M.V, M.U, M.A⟩, hM⟩

theorem ColorSpectrumStatement_to_torus (h : CMM.ColorSpectrumStatement) :
    AMM.ColorSpectrumStatement := by
  intro a ha
  exact h a.pathJob ha.2.2

theorem GradientOperatorStatement_to_torus (h : CMM.GradientOperatorStatement) :
    AMM.GradientOperatorStatement := by
  intro a ha
  exact h a.pathJob ha.2.2

theorem WeakProductStatement_to_torus (h : CMM.WeakProductStatement) :
    AMM.WeakProductStatement := by
  intro a ha M hM
  exact h a.pathJob ha.2.2 (torusMaps a M) hM

theorem TiltedSpectrumStatement_to_torus (h : CMM.TiltedSpectrumStatement) :
    AMM.TiltedSpectrumStatement := by
  intro a ha M hM
  exact h a.pathJob ha.2.2 (torusMaps a M) hM

theorem ProductRealizationStatement_to_torus (h : CMM.ProductRealizationStatement) :
    AMM.ProductRealizationStatement := by
  intro a ha M hM
  exact h a.pathJob ha.2.2 (torusMaps a M) hM

theorem TiltedLoopTraceStatement_to_torus
    (hFK : BHYP.FeynmanKacStatement) (h : CMM.TiltedLoopTraceStatement) :
    AMM.TiltedLoopTraceStatement := by
  intro _ _ a ha hW M hM
  exact h hFK a.pathJob ha.2.2 hW (torusMaps a M) hM

theorem FieldDerivativeSupplyStatement_to_torus (h : CMM.FieldDerivativeSupplyStatement) :
    AMM.FieldDerivativeSupplyStatement := fun q => h (SUPT.native q)

theorem FieldEnvelopeStatement_to_torus (h : CMM.FieldEnvelopeStatement) :
    AMM.FieldEnvelopeStatement := by
  intro a ha
  exact h a.pathJob ha.2.2

theorem FieldExpectationStatement_to_torus (hc : CMM.NeighborhoodCoverSupplyStatement)
    (he : CMM.FieldEnvelopeStatement) (h : CMM.FieldExpectationStatement) :
    AMM.FieldExpectationStatement := by
  intro _ _ a ha C ht hW J hJ u hu
  simpa only [AMM.Application.pathJob, SFLean.Full.W.AMM.sites_card,
    CMM.field, AMM.field, SUPT.native_density, SUPT.native, SUPT.density, Thermal.Slab.density,
    Thermal.Slab.physicalVolume, SUPT.length, SFLean.Full.Challenge.V2.Stiffness.integerLength] using
    h hc he a.pathJob ha.2.2 C ht hW J hJ u hu

theorem FieldIntegrationStatement_to_torus (h : CMM.FieldIntegrationStatement) :
    AMM.FieldIntegrationStatement := by
  intro a ha C ht hW hd he J hJ
  have he' : ∀ J, J ≤ a.pathJob.q.N → ∀ u ∈ Icc (0:ℝ) 1,
      (∫ X, ∑ i : Fin J, CMM.field a.pathJob (X i)
        ∂Thermal.Slab.fieldEquilibrium a.pathJob.q J (fun x => u*CMM.field a.pathJob x)) ≤
        (C/Thermal.Slab.delta a.pathJob.q)*Thermal.Slab.density a.pathJob.q*a.pathJob.sites.card*
          Thermal.Slab.finiteEta a.pathJob.constants a.pathJob.q a.pathJob.event
            a.pathJob.lam a.pathJob.nstar := by
    intro J' hJ' u hu
    simpa only [AMM.Application.pathJob, SFLean.Full.W.AMM.sites_card,
      CMM.field, AMM.field, SUPT.native_density] using he J' hJ' u hu
  simpa only [AMM.Application.pathJob, SFLean.Full.W.AMM.sites_card,
    CMM.field, AMM.field, SUPT.native_density] using h a.pathJob ha.2.2 C ht hW hd he' J hJ

theorem NativeProductTraceStatement_to_torus (h : CMM.NativeProductTraceStatement) :
    AMM.NativeProductTraceStatement := by
  intro _ a ha
  exact h a.pathJob ha.2.2

theorem OccupationEnumerationStatement_to_torus (h : CMM.OccupationEnumerationStatement) :
    AMM.OccupationEnumerationStatement := by
  intro a ha
  exact h a.pathJob ha.2.2

theorem OccupationFactorizationStatement_to_torus (h : CMM.OccupationFactorizationStatement) :
    AMM.OccupationFactorizationStatement := by
  intro a ha
  exact h a.pathJob ha.2.2

theorem CanonicalPaymentStatement_to_torus (h : CMM.CanonicalPaymentStatement) :
    AMM.CanonicalPaymentStatement := by
  intro ht a ha
  exact h ht a.pathJob ha.2.2

theorem AuxiliaryHeatTraceStatement_to_torus (h : CMM.AuxiliaryHeatTraceStatement) :
    AMM.AuxiliaryHeatTraceStatement := by
  obtain ⟨C, hC, hh⟩ := h
  exact ⟨C, hC, fun q => hh (SUPT.native q)⟩

theorem CanonicalCycleStatement_to_torus (h : CMM.CanonicalCycleStatement) :
    AMM.CanonicalCycleStatement := by
  intro a ha
  exact h a.pathJob ha.2.2

theorem CycleIndexStatement_to_torus (hh : CMM.AuxiliaryHeatTraceStatement)
    (hc : CMM.CanonicalCycleStatement) (h : CMM.CycleIndexStatement) :
    AMM.CycleIndexStatement := by
  intro _ _ a ha
  exact h hh hc a.pathJob ha.2.2

theorem GrandExponentialStatement_to_torus (h : CMM.GrandExponentialStatement) :
    AMM.GrandExponentialStatement := by
  intro a ha
  exact h a.pathJob ha.2.2

theorem CycleSeriesBoundStatement_to_torus (hh : CMM.AuxiliaryHeatTraceStatement)
    (h : CMM.CycleSeriesBoundStatement) : AMM.CycleSeriesBoundStatement := by
  intro _
  obtain ⟨C, hC, hb⟩ := h hh
  refine ⟨C, hC, ?_⟩
  intro C' hC' a ha n hn
  simpa only [AMM.Application.pathJob, SFLean.Full.W.AMM.sites_card,
    CMM.field, AMM.field, SUPT.native_density, SUPT.native, SUPT.density, Thermal.Slab.density,
    Thermal.Slab.physicalVolume, SUPT.length, SFLean.Full.Challenge.V2.Stiffness.integerLength] using hb C' hC' a.pathJob ha.2.2 n hn

end SFLean.Full.W.CMM
