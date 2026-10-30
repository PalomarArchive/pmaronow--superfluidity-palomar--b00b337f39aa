module

public import SFLean.Full.Contrib.CMM08.Energy
public import SFLean.W.SDX016.Regularity

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CMM08
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.CMM08

theorem sector_carrier_eq_top (a : Contrib.CMM.Application)
    (D : SectorData (d := 3) a.geometry) (hD : PathDirichletLinked a D.K)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    Operators.physicalSpace (sectorDomain a σ) = ⊤ := by
  obtain ⟨grad, hid⟩ := hD.2
  apply top_unique
  intro f _
  have hsub : formDomain (D.K σ) ⊆
      (Operators.physicalSpace (sectorDomain a σ) : Set (SectorSpace a.geometry σ)) := by
    intro g hg
    obtain ⟨z, hz, hs⟩ := ((hid σ).1 g).mp hg
    rw [← hs]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨z, hz, rfl⟩)
  have hclosed : IsClosed
      (Operators.physicalSpace (sectorDomain a σ) : Set (SectorSpace a.geometry σ)) :=
    isClosed_closure
  apply closure_minimal hsub hclosed
  rw [(SDX016.formDomain_dense (D.K σ)).closure_eq]
  exact mem_univ f

def sectorCarrierEquiv (a : Contrib.CMM.Application)
    (D : SectorData (d := 3) a.geometry) (hD : PathDirichletLinked a D.K)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    SectorSpace a.geometry σ ≃ₗᵢ[ℂ] Operators.physicalSpace (sectorDomain a σ) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (LinearMap.id : SectorSpace a.geometry σ →ₗ[ℂ] _).codRestrict _
        (fun f => by rw [sector_carrier_eq_top a D hD σ]; exact Submodule.mem_top)
      norm_map' := fun _ => rfl }
    (fun f => ⟨f, Subtype.ext rfl⟩)

theorem sectorCarrierEquiv_coe (a : Contrib.CMM.Application)
    (D : SectorData (d := 3) a.geometry) (hD : PathDirichletLinked a D.K)
    (σ : Assignment a.q.N (a.nstar + 1)) (f : SectorSpace a.geometry σ) :
    (sectorCarrierEquiv a D hD σ f : SectorSpace a.geometry σ) = f := rfl

theorem sector_formValue (a : Contrib.CMM.Application)
    (D : SectorData (d := 3) a.geometry)
    (grad : ∀ σ, SectorSpace a.geometry σ → (Fin a.q.N × Fin 3) → SectorSpace a.geometry σ)
    (hid : SectorHamiltonianIdentificationStatement a.geometry 3
      (sectorSmoothCore a.geometry (pathCharts a)) D.K grad)
    (σ : Assignment a.q.N (a.nstar + 1)) (f : SectorSpace a.geometry σ)
    (hf : f ∈ formDomain (D.K σ)) :
    sectorForm a σ (assembledJet a.geometry σ f (grad σ f)) = formValue (D.K σ) f := by
  have he := congrArg Complex.re ((hid σ).2.2 f hf f hf)
  change formValue (D.K σ) f = _ at he
  simpa [sectorForm, sectorKineticPair, assembledJet, Complex.mul_re,
    inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using he.symm

end SFLean.Full.W.CMM08
