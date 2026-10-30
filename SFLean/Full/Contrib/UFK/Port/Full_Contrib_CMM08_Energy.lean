module

public import SFLean.Full.Contrib.CMM08.Energy
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CMM08


open MeasureTheory Set
open scoped ENNReal BigOperators

open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich

/-- Regroup Euclidean coordinates and transport the compact smooth graph core,
the constant gap potential, and the product of the one-particle bridge laws. -/
def P_Contrib_CMM08_EuclideanSectorEnergyTransportStatement : Prop :=
  SFLean.Full.Contrib.UFK.EuclideanStatement → ∀ a : _root_.SFLean.Full.Contrib.CMM.Application, a.Valid →
    ∀ U : _root_.Set _root_.SFLean.Full.Defs.Paths.R3, a.q.geometry = .container U →
      ∀ σ : _root_.SFLean.Full.Thermal.Sandwich.Assignment a.q.N (a.nstar + 1), _root_.SFLean.Full.Contrib.CMM08.NativeSectorEnergyStatement a σ

/-- Pass through the flat quotient, including every winding lift, then transport
the compact smooth graph core back to the native representative law. -/
def P_Contrib_CMM08_PeriodicSectorEnergyTransportStatement : Prop :=
  SFLean.Full.Contrib.UFK.PeriodicStatement → ∀ a : _root_.SFLean.Full.Contrib.CMM.Application, a.Valid →
    ∀ L : _root_.SFLean.Full.Defs.Paths.Length, a.q.geometry = .torus L →
      ∀ σ : _root_.SFLean.Full.Thermal.Sandwich.Assignment a.q.N (a.nstar + 1), _root_.SFLean.Full.Contrib.CMM08.NativeSectorEnergyStatement a σ

end SFLean.Full.Contrib.UFK
