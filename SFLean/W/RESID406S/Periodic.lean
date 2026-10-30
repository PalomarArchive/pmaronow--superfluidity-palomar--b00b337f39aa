module

public import SFLean.W.RESID406S.Windings
public import SFLean.W.CMM24.KernelBounds
public import SFLean.Full.Contrib.RESID406.Transport

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID406S
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib

theorem PeriodicWeightedKernelStatement_holds : RESID406.PeriodicWeightedKernelStatement := by
  intro a ha L hgeo W hW σ t
  have hrep : ∀ᵐ X ∂CMM08.sectorLaw a σ,
      RESID311.representative a.q.N L (RESID311.project a.q.N L X) = X := by
    apply ae_restrict_of_ae
    change ∀ᵐ X ∂Thermal.Slab.positionLaw a.q.geometry a.q.N, _
    rw [hgeo]
    exact RESID311.representative_project a.q.N L
  let : IsFiniteMeasure (CMM08.sectorLaw a σ) := CMM08.sector_law_finite a ha σ
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrep,
    Measure.quasiMeasurePreserving_snd.ae hrep] with xy hx hy
  have hm : BHYP.periodicMass (Direction a.q.N) L (RESID311.rates σ)
      (RESID311.allowed a L σ) (RESID406.periodicPotential a W L σ) t
      (RESID311.project a.q.N L xy.1) (RESID311.project a.q.N L xy.2) =
      CMM.mixedFieldKernel a W t.val σ xy.1 xy.2 := by
    rw [periodicMass_eq_tsum a ha L hgeo W hW σ t, hx, hy,
      mixedFieldKernel_eq_tsum a ha L hgeo W σ t]
  unfold BHYP.periodicKernel RESID313.weightedSectorKernel
  rw [hm, ite_eq_right (CMM24.mixedFieldKernel_ne_top a W hW t.val t.property.le σ xy.1 xy.2)]

end SFLean.Full.W.RESID406S
