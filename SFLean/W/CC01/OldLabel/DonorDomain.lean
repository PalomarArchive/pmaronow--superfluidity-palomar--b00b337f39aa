module

public import SFLean.W.CC01.OldLabel.DensityTests
public import SFLean.W.F2OP007.FormTransport

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.OldLabel
open SFLean.Full.Operators SFLean.Full.Normal

def oldTestJets (n : ℕ) (L : Length) (a : ℝ) : Set (OAI.HardSphere.Jet (n + 1) L) :=
  {u | ∃ f : OAI.HardSphere.SmoothTest (n + 1) L a,
    (∀ (σ : Equiv.Perm (Fin n)) X, f.toFun (oldPermute σ X) = f.toFun X) ∧ f.jet = u}

theorem image_distinguishedSmoothJets (n : ℕ) (L : Length) (a : ℝ) :
    oaiJetMap (F2OP007.scalarTransport (n + 1) L) '' distinguishedSmoothJets n L a =
      oldTestJets n L a := by
  let e := F2OP007.scalarTransport (n + 1) L
  have he := F2OP007.scalarTransport_ae (n + 1) L
  ext v
  constructor
  · rintro ⟨u, ⟨f, hs, hc, ha, hsym, hf, hg, rfl⟩, rfl⟩
    let g : OAI.HardSphere.SmoothTest (n + 1) L a :=
      { toFun := f
        smooth := hs
        compact := hc
        support_allowed := by
          rw [← oaiAllowedEquality (n + 1) L a]
          exact ha
        memLp := by
          rw [← OPW009.torusLaw_eq (n + 1) L]
          exact hf
        partial_memLp := by
          intro p
          change MemLp (torusDerivative (n + 1) L f p) 2 _
          rw [← OPW009.torusLaw_eq (n + 1) L]
          exact hg p }
    refine ⟨g, hsym, ?_⟩
    apply Prod.ext
    · exact (OPW003.transport_toLp OPW009.torusLaw_eq e he hf g.memLp).symm
    · funext p
      exact (OPW003.transport_toLp OPW009.torusLaw_eq e he (hg p) (g.partial_memLp p)).symm
  · rintro ⟨f, hsym, rfl⟩
    have hf : MemLp f.toFun 2 (torusLaw (n + 1) L) := by
      rw [OPW009.torusLaw_eq]
      exact f.memLp
    have hg : ∀ p, MemLp (torusDerivative (n + 1) L f.toFun p) 2 (torusLaw (n + 1) L) := by
      intro p
      rw [OPW009.torusLaw_eq]
      exact f.partial_memLp p
    refine ⟨makeJet (hf.toLp f.toFun)
      (fun p => (hg p).toLp (torusDerivative (n + 1) L f.toFun p)), ?_, ?_⟩
    · refine ⟨f.toFun, f.smooth, f.compact, ?_, hsym, hf, hg, rfl⟩
      rw [oaiAllowedEquality (n + 1) L a]
      exact f.support_allowed
    · apply Prod.ext
      · exact OPW003.transport_toLp OPW009.torusLaw_eq e he hf f.memLp
      · funext p
        exact OPW003.transport_toLp OPW009.torusLaw_eq e he (hg p) (f.partial_memLp p)

theorem image_distinguishedDomain (n : ℕ) (L : Length) (a : ℝ) :
    oaiJetMap (F2OP007.scalarTransport (n + 1) L) '' distinguishedDomain n L a =
      closure (oldTestJets n L a) := by
  change (OPW003.jetHomeomorph (F2OP007.scalarTransport (n + 1) L)) ''
    closure (distinguishedSmoothJets n L a) = _
  rw [Homeomorph.image_closure]
  exact congrArg closure (image_distinguishedSmoothJets n L a)

theorem donor_mem_dirichlet {n : ℕ} {L : Length} {a : ℝ}
    {u : TorusJet (n + 1) L} (hu : u ∈ distinguishedDomain n L a) :
    oaiJetMap (F2OP007.scalarTransport (n + 1) L) u ∈
      OAI.HardSphere.dirichletDomain (n + 1) L a := by
  have hm : oaiJetMap (F2OP007.scalarTransport (n + 1) L) u ∈
      closure (oldTestJets n L a) := by
    rw [← image_distinguishedDomain]
    exact ⟨u, hu, rfl⟩
  exact closure_mono (by rintro v ⟨f, _, rfl⟩; exact ⟨f, rfl⟩) hm

def oldJetSum (n : ℕ) (L : Length) (v : OAI.HardSphere.Jet (n + 1) L) :
    OAI.HardSphere.Jet (n + 1) L :=
  ∑ σ : Equiv.Perm (Fin n), OAI.HardSphere.permutationJet (fixFirst σ) v

theorem oldJetSum_mem_image {n : ℕ} {L : Length} {a : ℝ}
    {v : OAI.HardSphere.Jet (n + 1) L}
    (hv : v ∈ OAI.HardSphere.dirichletDomain (n + 1) L a) :
    oldJetSum n L v ∈
      oaiJetMap (F2OP007.scalarTransport (n + 1) L) '' distinguishedDomain n L a := by
  rw [image_distinguishedDomain]
  apply map_mem_closure
    (continuous_finsetSum Finset.univ
      (fun σ _ => (OAI.HardSphere.permutationJet (fixFirst σ)).continuous)) hv
  rintro _ ⟨f, rfl⟩
  obtain ⟨g, hg, hj⟩ := OPW003.exists_sum_test Finset.univ
    (fun σ : Equiv.Perm (Fin n) => f.permute (fixFirst σ))
  refine ⟨g, ?_, ?_⟩
  · intro τ X
    rw [hg]
    simp only [Finset.sum_apply, OAI.HardSphere.SmoothTest.permute, Function.comp_apply]
    change (∑ σ : Equiv.Perm (Fin n),
      f.toFun (torusPermute (fixFirst σ) (oldPermute τ X))) =
        ∑ σ : Equiv.Perm (Fin n), f.toFun (torusPermute (fixFirst σ) X)
    simp only [fixFirst_permute, NIX021.oldPermute_comp]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => f.toFun (oldPermute σ X))
  · simpa only [OAI.HardSphere.SmoothTest.jet_permute] using hj

theorem donor_oldPullback_fixed {n : ℕ} {L : Length} {a : ℝ}
    {u : TorusJet (n + 1) L} (hu : u ∈ distinguishedDomain n L a)
    (σ : Equiv.Perm (Fin n)) :
    OAI.HardSphere.permutationJet (fixFirst σ)
      (oaiJetMap (F2OP007.scalarTransport (n + 1) L) u) =
        oaiJetMap (F2OP007.scalarTransport (n + 1) L) u := by
  let U := oaiJetMap (F2OP007.scalarTransport (n + 1) L) u
  have hUd := donor_mem_dirichlet hu
  apply OAI.HardSphere.dirichlet_scalar_injective
    (OAI.HardSphere.permutationJet_mem_domain (fixFirst σ) hUd) hUd
  have hm : scalar u ∈ physicalSpace (distinguishedDomain n L a) :=
    (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨u, hu, rfl⟩)
  have hi := distinguished_scalarTransport_invariant n L a ⟨scalar u, hm⟩ σ
  have hi' := Filter.Eventually.filter_mono
    (show MeasureTheory.ae (MeasureSpace.volume : Measure (Configuration (n + 1) L)) ≤
      MeasureTheory.ae (torusLaw (n + 1) L) by rw [OPW009.torusLaw_eq]) hi
  apply Lp.ext
  have hp := Lp.coeFn_compMeasurePreserving U.1
    (OAI.HardSphere.measurePreserving_permute (fixFirst σ))
  change OAI.HardSphere.permutationPullback (fixFirst σ) U.1 =ᵐ[
    (MeasureSpace.volume : Measure (Configuration (n + 1) L))]
    (fun X => U.1 (torusPermute (fixFirst σ) X)) at hp
  have hp' : OAI.HardSphere.permutationPullback (fixFirst σ) U.1 =ᵐ[
      (MeasureSpace.volume : Measure (Configuration (n + 1) L))]
      (fun X => U.1 (oldPermute σ X)) := by
    simpa only [fixFirst_permute] using hp
  exact hp'.trans hi'

end SFLean.Full.W.CC01.OldLabel
