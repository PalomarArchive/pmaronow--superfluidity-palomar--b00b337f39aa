module

public import SFLean.Full.Contrib.CMM.OpenDomains

@[expose] public section

noncomputable section
open Set
namespace SFLean.Full.W.CMM
open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Slab
open SFLean.Full.Thermal.Sandwich

theorem ContainerGeometryStatement_holds :
    SFLean.Full.Contrib.CMM.ContainerGeometryStatement := by
  intro a ha U hU
  exact SFLean.Full.W.F2SAN007.pathGeometricRealization_container a U hU ha

theorem ContainerColorBoundsStatement_holds :
    SFLean.Full.Contrib.CMM.ContainerColorBoundsStatement := by
  intro a ha U hU
  exact SFLean.Full.W.F2SAN007.pathColorBounds_container a U hU ha

theorem container_colorAllowed_iff (a : Application) (U) (hU : a.q.geometry = .container U)
    (σ : Assignment a.q.N (a.nstar+1)) (X : SFLean.Full.Defs.Paths.Start a.q.N) :
    X ∈ colorAllowed a.geometry σ ↔
      (∀ i, σ i = none → X i ∈ U) ∧
      (∀ i j, i ≠ j → σ i = none → σ j = none → radius a.q < ‖X i-X j‖) ∧
      ∀ i n, σ i = some n → X i ∈ neighborhood (.container U) a.sites n := by
  simp only [colorAllowed, Fix2.SAND.PathJob.geometry, hU, physicalRegion, distance,
    mem_ofPred_eq]

end SFLean.Full.W.CMM
