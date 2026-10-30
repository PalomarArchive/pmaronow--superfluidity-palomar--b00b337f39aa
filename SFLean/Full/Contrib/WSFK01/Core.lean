module

public import SFLean.W.WSFK01.L2

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.Contrib.WSFK01
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT
open SFLean.Full.W.WSFK
open SFLean.Full.W.WSFK01

/-- Coordinate regrouping and zero extension identify the two compact smooth cores. -/
def PeriodicSmoothJetTransportStatement : Prop :=
  ∀ (N C : ℕ) (L : Length) (B : ColorGeometry (Torus L) N C)
    (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L)) (σ : Assignment N C),
    Fix2.MAG.mapJet (extendL2 B hgeometry σ) ''
      Fix2.SAND.sectorSmoothCore B (torusCharts L) σ =
      BHYP.periodicSmoothJets (Direction N) L (flatAllowed B σ)

end SFLean.Full.Contrib.WSFK01
