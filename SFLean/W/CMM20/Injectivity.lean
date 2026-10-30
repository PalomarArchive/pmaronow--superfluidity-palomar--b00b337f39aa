module

public import SFLean.W.CMM20.Bounds
public import SFLean.W.AMM18.NativeInjective

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Topology ContDiff

namespace SFLean.Full.W.CMM20

open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND
open SFLean.Full.Defs.Paths

theorem native_core_scalar_injective (a : Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    Set.InjOn (fun z : SectorJet (d := 3) a.geometry σ => z none)
      (closure (sectorSmoothCore a.geometry (pathCharts a) σ)) := by
  cases hgeo : a.q.geometry with
  | torus L => exact AMM18.native_core_scalar_injective a ha L hgeo σ
  | container U =>
    let S := colorAllowed a.geometry σ
    let μ := a.geometry.law.restrict S
    have hS : IsOpen S := AMM18.native_colorAllowed_open a ha σ
    have hμ : μ = (configurationLebesgue a.q.N).restrict S := by
      change (SFLean.Full.Thermal.Slab.positionLaw a.q.geometry a.q.N).restrict S = _
      rw [hgeo]
      rfl
    have : IsAddHaarMeasure (configurationLebesgue a.q.N) := by
      unfold configurationLebesgue euclideanLebesgue
      infer_instance
    have : IsLocallyFiniteMeasure μ := by rw [hμ]; infer_instance
    have hae : ∀ᵐ x ∂μ, x ∈ S := ae_restrict_mem hS.measurableSet
    let q : Start a.q.N → Start a.q.N := fun x => fun i => (pathCharts a).project (x i)
    have hq : ∀ x ∈ S, q x = x := by
      intro x _
      change (fun i => SFLean.Full.Thermal.Slab.canonical a.q.geometry (x i)) = x
      rw [hgeo]
      rfl
    intro u hu w hw hs
    apply AMM18.weak_jets_scalar_injective μ S hS hae
      (fun p : Fin a.q.N × Fin 3 =>
        Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2))
      (sectorSmoothCore a.geometry (pathCharts a) σ) _ hu hw hs
    intro φ hφ hc hsub p z hz
    rcases hz with ⟨f, hfs, _hfc, _hs, hf, hdf, rfl⟩
    exact AMM18.smooth_lift_weak_pairing (configurationLebesgue a.q.N) S S
      (fun _ hx => hx) q hq μ hμ f hfs φ hφ hc hsub
      (Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2)) hf (hdf p)

end SFLean.Full.W.CMM20
