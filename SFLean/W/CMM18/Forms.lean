module

public import SFLean.W.CMM18.Core
public import SFLean.W.AMM18.NativeForms

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.CMM18
open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND
open SFLean.Full.W.SDX004

theorem coloredAction_gradient (P : PathJob) (hP : P.Valid)
    (hB : ColorBounds P.geometry) (hperm : PermutationInvariantLaw P.geometry)
    (D : SectorData (d := 3) P.geometry) (hD : PathDirichletLinked P D.K)
    (grad : ∀ σ, SectorSpace P.geometry σ → (Fin P.q.N × Fin 3) → SectorSpace P.geometry σ)
    (hID : SectorHamiltonianIdentificationStatement P.geometry 3
      (sectorSmoothCore P.geometry (pathCharts P)) D.K grad)
    (π : Equiv.Perm (Fin P.q.N)) {f : ColoredLabelled P.geometry}
    (hf : f ∈ formDomain (SDX035.finiteSumHamiltonian D.K))
    (σ : Assignment P.q.N (P.nstar+1)) (p : Fin P.q.N × Fin 3) :
    grad σ (coloredAction P.geometry hB hperm π f σ) p =
      AMM18.sectorPull P.geometry hB hperm π σ
        (grad (reindex π σ) (f (reindex π σ)) (π.symm p.1, p.2)) := by
  have hR := AMM18.coloredAction_formDomain P hB hperm D hD π hf
  rw [SDX035.finiteSumHamiltonian_domain] at hf hR
  have ht := (hID σ).2.1 _ (hR σ)
  have hs := AMM18.sectorJetPull_closure P.geometry hB hperm (pathCharts P) π σ
    ((hID (reindex π σ)).2.1 _ (hf (reindex π σ)))
  have he := native_core_scalar_injective P hP σ ht hs rfl
  exact congrArg (fun z : SectorJet (d := 3) P.geometry σ => z (some p)) he

theorem coloredAction_sectorPair (P : PathJob) (hP : P.Valid)
    (hB : ColorBounds P.geometry) (hperm : PermutationInvariantLaw P.geometry)
    (D : SectorData (d := 3) P.geometry) (hD : PathDirichletLinked P D.K)
    (grad : ∀ σ, SectorSpace P.geometry σ → (Fin P.q.N × Fin 3) → SectorSpace P.geometry σ)
    (hID : SectorHamiltonianIdentificationStatement P.geometry 3
      (sectorSmoothCore P.geometry (pathCharts P)) D.K grad)
    (π : Equiv.Perm (Fin P.q.N)) {f g : ColoredLabelled P.geometry}
    (hf : f ∈ formDomain (SDX035.finiteSumHamiltonian D.K))
    (hg : g ∈ formDomain (SDX035.finiteSumHamiltonian D.K))
    (σ : Assignment P.q.N (P.nstar+1)) :
    sectorKineticPair P.geometry 3 σ (grad σ)
        (coloredAction P.geometry hB hperm π f σ)
        (coloredAction P.geometry hB hperm π g σ) =
      sectorKineticPair P.geometry 3 (reindex π σ) (grad (reindex π σ))
        (f (reindex π σ)) (g (reindex π σ)) := by
  have hgradf := coloredAction_gradient P hP hB hperm D hD grad hID π hf
  have hgradg := coloredAction_gradient P hP hB hperm D hD grad hID π hg
  unfold sectorKineticPair
  simp_rw [hgradf, hgradg, (AMM18.sectorPull P.geometry hB hperm π σ).inner_map_map]
  have hscalar : inner ℂ (coloredAction P.geometry hB hperm π f σ)
      (coloredAction P.geometry hB hperm π g σ) =
      inner ℂ (f (reindex π σ)) (g (reindex π σ)) :=
    (AMM18.sectorPull P.geometry hB hperm π σ).inner_map_map _ _
  rw [hscalar, AMM18.sectorGap_reindex]
  congr 1
  apply Fintype.sum_equiv π.symm
  intro i
  simp only [kineticCoefficient, reindex, Equiv.apply_symm_apply]

theorem coloredAction_formPair (P : PathJob) (hP : P.Valid)
    (hB : ColorBounds P.geometry) (hperm : PermutationInvariantLaw P.geometry)
    (D : SectorData (d := 3) P.geometry) (hD : PathDirichletLinked P D.K)
    (π : Equiv.Perm (Fin P.q.N)) {f g : ColoredLabelled P.geometry}
    (hf : f ∈ formDomain (SDX035.finiteSumHamiltonian D.K))
    (hg : g ∈ formDomain (SDX035.finiteSumHamiltonian D.K)) :
    formPair (SDX035.finiteSumHamiltonian D.K)
        (coloredAction P.geometry hB hperm π f)
        (coloredAction P.geometry hB hperm π g) =
      formPair (SDX035.finiteSumHamiltonian D.K) f g := by
  obtain ⟨grad, hID⟩ := hD.2
  have hRf := AMM18.coloredAction_formDomain P hB hperm D hD π hf
  have hRg := AMM18.coloredAction_formDomain P hB hperm D hD π hg
  have hfs := (SDX035.finiteSumHamiltonian_domain D.K f).mp hf
  have hgs := (SDX035.finiteSumHamiltonian_domain D.K g).mp hg
  have hRfs := (SDX035.finiteSumHamiltonian_domain D.K _).mp hRf
  have hRgs := (SDX035.finiteSumHamiltonian_domain D.K _).mp hRg
  rw [SDX035.finiteSumHamiltonian_pair D.K hRf hRg,
    SDX035.finiteSumHamiltonian_pair D.K hf hg]
  calc
    _ = ∑ σ, sectorKineticPair P.geometry 3 (reindex π σ) (grad (reindex π σ))
        (f (reindex π σ)) (g (reindex π σ)) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [(hID σ).2.2 _ (hRfs σ) _ (hRgs σ)]
      exact coloredAction_sectorPair P hP hB hperm D hD grad hID π hf hg σ
    _ = ∑ σ, sectorKineticPair P.geometry 3 σ (grad σ) (f σ) (g σ) :=
      Fintype.sum_equiv (AMM18.assignmentReindex π) _ _ (fun _ => rfl)
    _ = _ := Finset.sum_congr rfl (fun σ _ => ((hID σ).2.2 _ (hfs σ) _ (hgs σ)).symm)

end SFLean.Full.W.CMM18
