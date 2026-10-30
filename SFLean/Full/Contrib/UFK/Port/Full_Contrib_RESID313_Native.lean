module

public import SFLean.Full.Contrib.RESID313.Native
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.RESID313


set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators

open SFLean.Full.Contrib.CMM SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3 Start)

/-- Weighted scalar FK in the native sector coordinates, before spectral or
simultaneous permutation restriction. The bound is common to all finite sectors. -/
def P_Contrib_RESID313_WeightedSectorEnergyTransportStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → ∀ a : _root_.SFLean.Full.Contrib.CMM.Application, a.Valid →
    ∀ W : _root_.SFLean.Full.Defs.Paths.R3 → ℝ, _root_.SFLean.Full.Thermal.Slab.boundedField a.q.geometry W →
    ∀ σ : _root_.SFLean.Full.Thermal.Sandwich.Assignment a.q.N (a.nstar + 1),
      _root_.SFLean.Full.Contrib.BHYP.KernelEnergyStatement (_root_.SFLean.Full.Contrib.CMM24.sectorLaw a σ) (_root_.SFLean.Full.Contrib.CMM08.sectorDomain a σ)
        (_root_.SFLean.Full.Contrib.RESID313.weightedSectorForm a W σ) (_root_.SFLean.Full.Contrib.RESID313.weightedSectorKernel a W σ) (_root_.SFLean.Full.Contrib.RESID313.energyBound a)

end SFLean.Full.Contrib.UFK
