module

public import SFLean.W.AMM18.NativeInjective

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Topology ContDiff

namespace SFLean.Full.W.CMM18
open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND
open SFLean.Full.Defs.Paths

theorem container_core_scalar_injective (P : PathJob) (hP : P.Valid)
    (U : Set R3) (hgeo : P.q.geometry = .container U)
    (σ : Assignment P.q.N (P.nstar+1)) :
    Set.InjOn (fun z : SectorJet (d := 3) P.geometry σ => z none)
      (closure (sectorSmoothCore P.geometry (pathCharts P) σ)) := by
  let S := colorAllowed P.geometry σ
  let μ := P.geometry.law.restrict S
  have hS : IsOpen S := AMM18.native_colorAllowed_open P hP σ
  have hμ : μ = (configurationLebesgue P.q.N).restrict S := by
    change (Thermal.Slab.positionLaw P.q.geometry P.q.N).restrict S = _
    rw [hgeo]
    rfl
  have : IsAddHaarMeasure (configurationLebesgue P.q.N) := by
    unfold configurationLebesgue euclideanLebesgue
    infer_instance
  have : IsLocallyFiniteMeasure μ := by rw [hμ]; infer_instance
  let q : Start P.q.N → Start P.q.N := fun x => fun i => (pathCharts P).project (x i)
  have hq : ∀ x ∈ S, q x = x := by
    intro x _
    change (fun i => Thermal.Slab.canonical P.q.geometry (x i)) = x
    rw [hgeo]
    rfl
  intro u hu w hw hs
  apply AMM18.weak_jets_scalar_injective μ S hS (ae_restrict_mem hS.measurableSet)
    (fun p : Fin P.q.N × Fin 3 => Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2))
    (sectorSmoothCore P.geometry (pathCharts P) σ) _ hu hw hs
  intro φ hφ hc hsub p z hz
  rcases hz with ⟨f, hfs, _hfc, _hfS, hf, hdf, rfl⟩
  exact AMM18.smooth_lift_weak_pairing (configurationLebesgue P.q.N) S S
    (fun _ hx => hx) q hq μ hμ f hfs φ hφ hc hsub
    (Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2)) hf (hdf p)

theorem native_core_scalar_injective (P : PathJob) (hP : P.Valid)
    (σ : Assignment P.q.N (P.nstar+1)) :
    Set.InjOn (fun z : SectorJet (d := 3) P.geometry σ => z none)
      (closure (sectorSmoothCore P.geometry (pathCharts P) σ)) := by
  cases hgeo : P.q.geometry with
  | torus L => exact AMM18.native_core_scalar_injective P hP L hgeo σ
  | container U => exact container_core_scalar_injective P hP U hgeo σ

end SFLean.Full.W.CMM18
