module

public import SFLean.W.AMM18.LocalPairing
public import SFLean.W.AMM18.Cell
public import SFLean.W.F2SAN007.ColorBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Topology ContDiff

namespace SFLean.Full.W.AMM18
open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND
open SFLean.Full.Defs.Paths

theorem native_colorAllowed_open (P : PathJob) (hP : P.Valid) (σ : Assignment P.q.N (P.nstar+1)) :
    IsOpen (colorAllowed P.geometry σ) := by
  apply F2SAN007.colorAllowed_isOpen P.geometry (F2SAN005.physicalRegion_open P hP)
    (fun n => F2SAN005.neighborhood_open _ _ _) _ σ
  change IsOpen {xy : R3 × R3 | Thermal.Slab.radius P.q <
    Thermal.Slab.distance P.q.geometry xy.1 xy.2}
  apply isOpen_lt continuous_const
  cases P.q.geometry <;> unfold Thermal.Slab.distance torusDistance project <;> fun_prop

theorem native_core_scalar_injective (P : PathJob) (hP : P.Valid)
    (L : Length) (hgeo : P.q.geometry = .torus L)
    (σ : Assignment P.q.N (P.nstar+1)) :
    Set.InjOn (fun z : SectorJet (d := 3) P.geometry σ => z none)
      (closure (sectorSmoothCore P.geometry (pathCharts P) σ)) := by
  let S := colorAllowed P.geometry σ
  let T := S ∩ fundamentalCube P.q.N L
  let U := S ∩ openCube P.q.N L
  let μ := P.geometry.law.restrict S
  have hS : IsOpen S := native_colorAllowed_open P hP σ
  have hμ : μ = (configurationLebesgue P.q.N).restrict T := by
    change (Thermal.Slab.positionLaw P.q.geometry P.q.N).restrict S = _
    rw [hgeo]
    exact Measure.restrict_restrict hS.measurableSet
  have : IsAddHaarMeasure (configurationLebesgue P.q.N) := by
    unfold configurationLebesgue euclideanLebesgue
    infer_instance
  have : IsLocallyFiniteMeasure μ := by rw [hμ]; infer_instance
  have hU : IsOpen U := hS.inter (openCube_open _ _)
  have hae : ∀ᵐ x ∂μ, x ∈ U := by
    have hcell : ∀ᵐ x ∂P.geometry.law, x ∈ openCube P.q.N L := by
      change ∀ᵐ x ∂Thermal.Slab.positionLaw P.q.geometry P.q.N, _
      rw [hgeo]
      exact openCube_ae _ _
    filter_upwards [ae_restrict_mem hS.measurableSet, ae_restrict_of_ae hcell] with x hx hc
    exact ⟨hx, hc⟩
  let q : Start P.q.N → Start P.q.N := fun x => fun i => (pathCharts P).project (x i)
  have hq : ∀ x ∈ U, q x = x := by
    intro x hx
    change (fun i => Thermal.Slab.canonical P.q.geometry (x i)) = x
    rw [hgeo]
    exact canonical_eq_of_mem_cube (openCube_subset _ _ hx.2)
  intro u hu w hw hs
  apply weak_jets_scalar_injective μ U hU hae
    (fun p : Fin P.q.N × Fin 3 => Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2))
    (sectorSmoothCore P.geometry (pathCharts P) σ) _ hu hw hs
  intro φ hφ hc hsub p z hz
  rcases hz with ⟨f, hfs, _hfc, _hS, hf, hdf, rfl⟩
  exact smooth_lift_weak_pairing (configurationLebesgue P.q.N) T U
    (fun x hx => ⟨hx.1, openCube_subset _ _ hx.2⟩) q hq μ hμ f hfs φ hφ hc hsub
    (Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2)) hf (hdf p)

end SFLean.Full.W.AMM18
