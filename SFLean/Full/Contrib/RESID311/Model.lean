module

public import SFLean.Full.Contrib.CMM08.Energy
public import SFLean.W.WSFK.BridgeCoordinates

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.Contrib.RESID311
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich

abbrev Flat (N : ℕ) (L : Length) := BHYP.Periodic (Direction N) L

def representative (N : ℕ) (L : Length) (x : Flat N L) : Start N :=
  Defs.Paths.representative N L ((W.WSFK.flatten N L).symm x)

def project (N : ℕ) (L : Length) (x : Start N) : Flat N L :=
  W.WSFK.flatten N L (projectConfiguration N L x)

def allowed (a : CMM.Application) (L : Length)
    (σ : Assignment a.q.N (a.nstar + 1)) : Set (Flat a.q.N L) :=
  representative a.q.N L ⁻¹' colorAllowed a.geometry σ

def rates {N C : ℕ} (σ : Assignment N C) (p : Direction N) : ℝ :=
  kineticCoefficient 3 σ p.1

def domain (a : CMM.Application) (L : Length)
    (σ : Assignment a.q.N (a.nstar + 1)) :=
  BHYP.periodicFormDomain (Direction a.q.N) L (allowed a L σ)

def form (a : CMM.Application) (L : Length)
    (σ : Assignment a.q.N (a.nstar + 1)) :=
  BHYP.scalarForm (BHYP.periodicLaw (Direction a.q.N) L) (rates σ)
    (fun _ => sectorGap a.geometry σ)

def mass (a : CMM.Application) (L : Length)
    (σ : Assignment a.q.N (a.nstar + 1)) :=
  BHYP.periodicMass (Direction a.q.N) L (rates σ) (allowed a L σ)
    (fun _ => sectorGap a.geometry σ)

def kernel (a : CMM.Application) (L : Length)
    (σ : Assignment a.q.N (a.nstar + 1)) :=
  BHYP.periodicKernel (Direction a.q.N) L (rates σ) (allowed a L σ)
    (fun _ => sectorGap a.geometry σ)

end SFLean.Full.Contrib.RESID311
