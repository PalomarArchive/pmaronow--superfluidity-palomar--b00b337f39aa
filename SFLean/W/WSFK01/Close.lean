module

public import SFLean.W.WSFK01.FormValue
public import SFLean.W.WSFK01.EnergyTransport

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.WSFK01
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT
open SFLean.Full.W.WSFK

theorem PeriodicFormTransportStatement_of_smoothCore
    (hcore : Contrib.WSFK01.PeriodicSmoothJetTransportStatement) :
    Contrib.WSFK.PeriodicFormTransportStatement := by
  intro N C L B D hgeometry _hB hD σ V hV M hM K _hK hfield hfk
  have hj := closedJetTransport B hgeometry σ (hcore N C L B hgeometry σ)
  let e := carrierEquiv B hgeometry σ hj D hD
  have hdom (f : SectorSpace B σ) :
      (∃ u ∈ flatDomain B σ, Operators.scalar u =
        (e f : Contrib.BHYP.PeriodicL2 (Direction N) L)) ↔ f ∈ formDomain K := by
    change (∃ u ∈ flatDomain B σ, Operators.scalar u = extendL2 B hgeometry σ f) ↔ _
    rw [hfield.1]
    exact scalar_domain_transport B hgeometry σ hj D hD f
  have hval (f : SectorSpace B σ) (hf : f ∈ formDomain K) :
      ∃ u ∈ flatDomain B σ, Operators.scalar u =
        (e f : Contrib.BHYP.PeriodicL2 (Direction N) L) ∧
        Contrib.BHYP.scalarForm (Contrib.BHYP.periodicLaw (Direction N) L)
          (flatRates σ) (flatPotential B σ V) u = formValue K f := by
    refine ⟨Fix2.MAG.mapJet (extendL2 B hgeometry σ)
      (assembledJet B σ f (D.grad σ f)), ?_, rfl, ?_⟩
    · rw [← hj]
      exact ⟨assembledJet B σ f (D.grad σ f),
        (hD.2 σ).2.1 f (hfield.1 ▸ hf), rfl⟩
    · exact transported_formValue B hgeometry σ D hD V hV M hM K hfield f hf
  obtain ⟨P, hP, hpair⟩ := energy_transport
    (Contrib.BHYP.periodicLaw (Direction N) L) (flatDomain B σ)
    (Contrib.BHYP.scalarForm (Contrib.BHYP.periodicLaw (Direction N) L)
      (flatRates σ) (flatPotential B σ V))
    (Contrib.BHYP.periodicKernel (Direction N) L (flatRates σ)
      (flatAllowed B σ) (flatPotential B σ V)) (|sectorGap B σ| + max 0 M)
    K e hdom hval hfk
  refine ⟨P, hP, ?_⟩
  intro t ht f g
  obtain ⟨hi, hp⟩ := hpair t ht f g
  have htr := kernelPair_transport B hgeometry σ
    (Contrib.BHYP.periodicKernel (Direction N) L (flatRates σ)
      (flatAllowed B σ) (flatPotential B σ V) ⟨t, ht⟩) f g hi
  exact ⟨htr.1, hp.trans htr.2⟩

end SFLean.Full.W.WSFK01
