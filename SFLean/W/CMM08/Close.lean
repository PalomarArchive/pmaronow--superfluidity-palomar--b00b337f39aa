module

public import SFLean.W.CMM08.Forms
public import SFLean.W.CMM08.Kernel
public import SFLean.W.WSFK01.EnergyTransport
public import SFLean.W.WSFK02.Uniqueness
public import SFLean.W.WSFK.Rows

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CMM08
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.CMM08

theorem sector_heat_of_energy (a : Contrib.CMM.Application) (ha : a.Valid)
    (D : SectorData (d := 3) a.geometry) (hD : PathDirichletLinked a D.K)
    (σ : Assignment a.q.N (a.nstar + 1)) (henergy : NativeSectorEnergyStatement a σ)
    (u : ℝ) (hu : 0 < u) :
    RealKernelRepresents (sectorLaw a σ) (heat (D.K σ) u) (a.sector u σ) := by
  obtain ⟨grad, hid⟩ := hD.2
  let e := sectorCarrierEquiv a D hD σ
  have hdomain (f : SectorSpace a.geometry σ) :
      (∃ z ∈ sectorDomain a σ, Operators.scalar z =
        (e f : SectorSpace a.geometry σ)) ↔ f ∈ formDomain (D.K σ) :=
    ((hid σ).1 f).symm
  have hvalue (f : SectorSpace a.geometry σ) (hf : f ∈ formDomain (D.K σ)) :
      ∃ z ∈ sectorDomain a σ, Operators.scalar z =
        (e f : SectorSpace a.geometry σ) ∧ sectorForm a σ z = formValue (D.K σ) f :=
    ⟨assembledJet a.geometry σ f (grad σ f), (hid σ).2.1 f hf, rfl,
      sector_formValue a D grad hid σ f hf⟩
  obtain ⟨P, hP, hpair⟩ := WSFK01.energy_transport (sectorLaw a σ)
    (sectorDomain a σ) (sectorForm a σ) (sectorKernel a σ)
    |sectorGap a.geometry σ| (D.K σ) e hdomain hvalue henergy
  have hPu : P u = heat (D.K σ) u :=
    WSFK02.SpectralEnergyUniquenessStatement_holds _ _ (D.K σ) (hD.1 σ)
      P |sectorGap a.geometry σ| (abs_nonneg _) hP u hu
  let : IsFiniteMeasure (sectorLaw a σ) := sector_law_finite a ha σ
  obtain ⟨C, _, hC⟩ := sector_uniform_bound a u σ
  apply WSFK.represents_of_bounded_pairings (sectorLaw a σ) (heat (D.K σ) u)
    (a.sector u σ) (measurable_sector a ha u σ) C hC
  intro f g
  have hp := hpair u hu f g
  rw [hPu] at hp
  exact hp

theorem SectorFKDictionaryStatement_of_residuals
    (hEuclidean : EuclideanSectorEnergyTransportStatement)
    (hPeriodic : PeriodicSectorEnergyTransportStatement) :
    Contrib.CMM.SectorFKDictionaryStatement := by
  intro h a ha D hD u hu σ
  apply sector_heat_of_energy a ha D hD σ ?_ u hu
  cases hg : a.q.geometry with
  | torus L => exact hPeriodic h.2.1 a ha L hg σ
  | container U => exact hEuclidean h.1 a ha U hg σ

end SFLean.Full.W.CMM08
