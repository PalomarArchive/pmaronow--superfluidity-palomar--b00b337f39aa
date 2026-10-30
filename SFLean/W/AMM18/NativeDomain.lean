module

public import SFLean.W.AMM18.Reindex
public import SFLean.W.AMM18.Symmetric
public import SFLean.W.SDX021.FormDomain

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.AMM18
open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND
open SFLean.Full.W.SDX004

theorem coloredAction_formDomain (P : PathJob)
    (hB : ColorBounds P.geometry) (hperm : PermutationInvariantLaw P.geometry)
    (D : SectorData (d := 3) P.geometry) (hD : PathDirichletLinked P D.K)
    (π : Equiv.Perm (Fin P.q.N)) {f : ColoredLabelled P.geometry}
    (hf : f ∈ formDomain (SDX035.finiteSumHamiltonian D.K)) :
    coloredAction P.geometry hB hperm π f ∈ formDomain (SDX035.finiteSumHamiltonian D.K) := by
  obtain ⟨grad, hID⟩ := hD.2
  rw [SDX035.finiteSumHamiltonian_domain] at hf ⊢
  intro σ
  apply ((hID σ).1 _).mpr
  obtain ⟨z, hz, hs⟩ := ((hID (reindex π σ)).1 _).mp (hf (reindex π σ))
  refine ⟨sectorJetPull P.geometry hB hperm π σ z,
    sectorJetPull_closure P.geometry hB hperm (pathCharts P) π σ hz, ?_⟩
  change sectorPull P.geometry hB hperm π σ (z none) = _
  rw [hs]
  rfl

theorem ColorProjectionDomainStatement_holds :
    Contrib.AMM18.ColorProjectionDomainStatement := by
  intro a ha D hD f hf
  let hB := geometry_colorBounds a.pathJob ha.2.2
  let hperm := geometry_permutationInvariant a.pathJob
  rw [colorProjection_eq_average a hB hperm, groupAverage_apply]
  apply SDX021.formDomain_smul
  exact (SDX021.formSubmodule (SDX035.finiteSumHamiltonian D.K)).sum_mem
    (fun π _ => coloredAction_formDomain a.pathJob hB hperm D hD π hf)

end SFLean.Full.W.AMM18
