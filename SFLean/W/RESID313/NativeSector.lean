module

public import SFLean.Full.Contrib.RESID313.Native
public import SFLean.W.RESID313.EnergyTransport
public import SFLean.W.CMM08.Forms
public import SFLean.W.CMM24.Bounds
public import SFLean.W.WSFK.Rows

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID313
open SFLean.Full.Contrib.CMM SFLean.Full.Contrib.RESID313
open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND

theorem energyBound_nonneg (a : Application) : 0 ≤ energyBound a :=
  add_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Nat.cast_nonneg _)

theorem weighted_sector_family (a : Application)
    (W : Defs.Paths.R3 → ℝ) (D : SectorData (d := 3) a.geometry)
    (hD : PathDirichletLinked a D.K) (σ : Assignment a.q.N (a.nstar + 1))
    (henergy : Contrib.BHYP.KernelEnergyStatement (Contrib.CMM24.sectorLaw a σ)
      (Contrib.CMM08.sectorDomain a σ) (weightedSectorForm a W σ)
      (weightedSectorKernel a W σ) (energyBound a)) :
    ∃ P : ℝ → SectorSpace a.geometry σ →L[ℂ] SectorSpace a.geometry σ,
      EnergyFamily (formDomain (D.K σ)) (sectorValue a W D σ) P (energyBound a) ∧
      ∀ t (ht : 0 < t) (f g : SectorSpace a.geometry σ),
        Integrable (Contrib.BHYP.kernelPair (Contrib.CMM24.sectorLaw a σ)
          (weightedSectorKernel a W σ ⟨t, ht⟩) f g)
          ((Contrib.CMM24.sectorLaw a σ).prod (Contrib.CMM24.sectorLaw a σ)) ∧
        inner ℂ g (P t f) = ∫ z, Contrib.BHYP.kernelPair
          (Contrib.CMM24.sectorLaw a σ) (weightedSectorKernel a W σ ⟨t, ht⟩)
          f g z ∂((Contrib.CMM24.sectorLaw a σ).prod (Contrib.CMM24.sectorLaw a σ)) := by
  obtain ⟨grad, hid⟩ := hD.2
  let e := CMM08.sectorCarrierEquiv a D hD σ
  have hdom (f : SectorSpace a.geometry σ) :
      (∃ z ∈ Contrib.CMM08.sectorDomain a σ,
        Operators.scalar z = (e f : SectorSpace a.geometry σ)) ↔
          f ∈ formDomain (D.K σ) := ((hid σ).1 f).symm
  have hval (f : SectorSpace a.geometry σ) (hf : f ∈ formDomain (D.K σ)) :
      ∃ z ∈ Contrib.CMM08.sectorDomain a σ,
        Operators.scalar z = (e f : SectorSpace a.geometry σ) ∧
          weightedSectorForm a W σ z = sectorValue a W D σ f := by
    refine ⟨assembledJet a.geometry σ f (grad σ f), (hid σ).2.1 f hf, rfl, ?_⟩
    unfold weightedSectorForm sectorValue
    rw [CMM08.sector_formValue a D grad hid σ f hf]
    rfl
  exact kernelEnergy_transport (Contrib.CMM08.sectorLaw a σ)
    (Contrib.CMM08.sectorDomain a σ) (weightedSectorForm a W σ)
    (weightedSectorKernel a W σ) (energyBound a)
    (formDomain (D.K σ)) (sectorValue a W D σ) e hdom hval henergy

theorem weighted_sector_represents (a : Application) (ha : a.Valid)
    (W : Defs.Paths.R3 → ℝ) (hW : Thermal.Slab.boundedField a.q.geometry W)
    (σ : Assignment a.q.N (a.nstar + 1))
    (P : ℝ → SectorSpace a.geometry σ →L[ℂ] SectorSpace a.geometry σ)
    (hp : ∀ t (ht : 0 < t) (f g : SectorSpace a.geometry σ),
      Integrable (Contrib.BHYP.kernelPair (Contrib.CMM24.sectorLaw a σ)
        (weightedSectorKernel a W σ ⟨t, ht⟩) f g)
        ((Contrib.CMM24.sectorLaw a σ).prod (Contrib.CMM24.sectorLaw a σ)) ∧
      inner ℂ g (P t f) = ∫ z, Contrib.BHYP.kernelPair
        (Contrib.CMM24.sectorLaw a σ) (weightedSectorKernel a W σ ⟨t, ht⟩)
        f g z ∂((Contrib.CMM24.sectorLaw a σ).prod (Contrib.CMM24.sectorLaw a σ)))
    (t : ℝ) (ht : 0 < t) :
    RealKernelRepresents (Contrib.CMM24.sectorLaw a σ) (P t)
      (fun X Y => (mixedFieldKernel a W t σ X Y).toReal) := by
  let := CMM24.sectorLaw_finite a ha σ
  refine WSFK.represents_of_bounded_pairings (Contrib.CMM24.sectorLaw a σ) (P t)
    (fun X Y => (mixedFieldKernel a W t σ X Y).toReal)
    (Complex.measurable_ofReal.comp
      (CMM24.measurable_mixedFieldKernel a ha W hW t σ).ennreal_toReal)
    (CMM24.mixedBound a t σ).toReal ?_ ?_
  · intro X Y
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (CMM24.mixedBound_ne_top a t σ)
      (CMM24.mixedFieldKernel_uniform_bound a W hW t ht.le σ X Y)
  · intro f g
    exact hp t ht f g

end SFLean.Full.W.RESID313
