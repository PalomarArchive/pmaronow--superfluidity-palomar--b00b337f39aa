module

public import SFLean.W.AMM18.NativeInjective
public import SFLean.W.F2SAN001.Representation

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Topology ContDiff

namespace SFLean.Full.W.CMM07
open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths

theorem container_core_scalar_injective (a : PathJob) (ha : a.Valid)
    (U : Set R3) (hgeo : a.q.geometry = .container U)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    Set.InjOn (fun z : SectorJet (d := 3) a.geometry σ => z none)
      (closure (sectorSmoothCore a.geometry (pathCharts a) σ)) := by
  let S := colorAllowed a.geometry σ
  let μ := a.geometry.law.restrict S
  have hS : IsOpen S := AMM18.native_colorAllowed_open a ha σ
  have hμ : μ = (configurationLebesgue a.q.N).restrict S := by
    change (Thermal.Slab.positionLaw a.q.geometry a.q.N).restrict S = _
    rw [hgeo]
    rfl
  have : IsAddHaarMeasure (configurationLebesgue a.q.N) := by
    unfold configurationLebesgue euclideanLebesgue
    infer_instance
  have : IsLocallyFiniteMeasure μ := by rw [hμ]; infer_instance
  let q : Start a.q.N → Start a.q.N := fun x => fun i => (pathCharts a).project (x i)
  have hq : ∀ x ∈ S, q x = x := by
    intro x _
    change (fun i => Thermal.Slab.canonical a.q.geometry (x i)) = x
    rw [hgeo]
    rfl
  intro u hu w hw hs
  apply AMM18.weak_jets_scalar_injective μ S hS (ae_restrict_mem hS.measurableSet)
    (fun p : Fin a.q.N × Fin 3 =>
      Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2))
    (sectorSmoothCore a.geometry (pathCharts a) σ) _ hu hw hs
  intro φ hφ hc hsub p z hz
  rcases hz with ⟨f, hfs, _hfc, _hs, hf, hdf, rfl⟩
  exact AMM18.smooth_lift_weak_pairing (configurationLebesgue a.q.N) S S
    (fun _ hx => hx) q hq μ hμ f hfs φ hφ hc hsub
    (Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2)) hf (hdf p)

theorem native_core_scalar_injective (a : PathJob) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    Set.InjOn (fun z : SectorJet (d := 3) a.geometry σ => z none)
      (closure (sectorSmoothCore a.geometry (pathCharts a) σ)) := by
  cases hgeo : a.q.geometry with
  | torus L => exact AMM18.native_core_scalar_injective a ha L hgeo σ
  | container U => exact container_core_scalar_injective a ha U hgeo σ

theorem native_sector_closedForm (a : PathJob) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    Operators.IsClosedForm (closure (sectorSmoothCore a.geometry (pathCharts a) σ))
      (F2SAN001.sectorJetValue a.geometry 3 σ) := by
  exact F2SAN001.sectorClosedForm_of_injective a.geometry (pathCharts a) 3
    (by norm_num) σ (native_core_scalar_injective a ha σ)

theorem native_sector_formRepresentation (a : PathJob) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    Operators.HasSelfAdjointOperator
        (closure (sectorSmoothCore a.geometry (pathCharts a) σ))
        (F2SAN001.sectorJetPair a.geometry 3 σ) ∧
      (Operators.HasCompactFormEmbedding
        (closure (sectorSmoothCore a.geometry (pathCharts a) σ)) →
        Operators.HasCompactResolvent
          (closure (sectorSmoothCore a.geometry (pathCharts a) σ))
          (F2SAN001.sectorJetPair a.geometry 3 σ)) := by
  exact F2SAN001.sectorFormRepresentation_of_injective a.geometry (pathCharts a) 3
    (by norm_num) σ (native_core_scalar_injective a ha σ)

end SFLean.Full.W.CMM07
