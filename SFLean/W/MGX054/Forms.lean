module

public import SFLean.W.MGX054.Transport

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX054

open SFLean.Full.Operators SFLean.Full.Magnetic

theorem smoothJet_transport (p : Problem)
    (f : OAI.HardSphere.SmoothTest p.N p.M (-1)) :
    (jetEquiv p.N p.M).symm
      ((OAI.HardSphere.hilbertJetEquiv p.N p.M).symm f.jet) ∈
        smoothJets (freeProblem p) := by
  have hf : MemLp f.toFun 2 (torusLaw p.N p.M) := by
    rw [torusLaw_eq p.N p.M]
    exact f.memLp
  have hg : ∀ d, MemLp (torusDerivative p.N p.M f.toFun d) 2 (torusLaw p.N p.M) := by
    intro d
    rw [torusLaw_eq p.N p.M]
    exact f.partial_memLp d
  refine ⟨f.toFun, f.smooth, f.compact, subset_univ _, hf, hg, ?_⟩
  apply (jetEquiv p.N p.M).injective
  rw [(jetEquiv p.N p.M).apply_symm_apply]
  apply (OAI.HardSphere.hilbertJetEquiv p.N p.M).injective
  rw [(OAI.HardSphere.hilbertJetEquiv p.N p.M).apply_symm_apply]
  apply Prod.ext
  · exact (lpLawEquiv_toLp (torusLaw_eq p.N p.M) f.toFun hf).symm
  · funext d
    exact (lpLawEquiv_toLp (torusLaw_eq p.N p.M)
      (torusDerivative p.N p.M f.toFun d) (hg d)).symm

theorem freeForm_transport (p : Problem)
    (v : OAI.HardSphere.hilbertDomain p.N p.M (-1)) :
    (jetEquiv p.N p.M).symm (v : OAI.HardSphere.HilbertJet p.N p.M) ∈
      formDomain (freeProblem p) := by
  let F : OAI.HardSphere.Jet p.N p.M → Jet p := fun z =>
    (jetEquiv p.N p.M).symm ((OAI.HardSphere.hilbertJetEquiv p.N p.M).symm z)
  have hF : Continuous F :=
    (jetEquiv p.N p.M).symm.continuous.comp
      (OAI.HardSphere.hilbertJetEquiv p.N p.M).symm.continuous
  have hsub : OAI.HardSphere.dirichletDomain p.N p.M (-1) ⊆
      F ⁻¹' formDomain (freeProblem p) := by
    apply closure_minimal
    · rintro _ ⟨f, rfl⟩
      exact subset_closure (smoothJet_transport p f)
    · exact isClosed_closure.preimage hF
  have hv : OAI.HardSphere.hilbertJetEquiv p.N p.M
      (v : OAI.HardSphere.HilbertJet p.N p.M) ∈
        OAI.HardSphere.dirichletDomain p.N p.M (-1) := v.property
  have hm := hsub hv
  change (jetEquiv p.N p.M).symm ((OAI.HardSphere.hilbertJetEquiv p.N p.M).symm
    (OAI.HardSphere.hilbertJetEquiv p.N p.M (v : OAI.HardSphere.HilbertJet p.N p.M))) ∈
      formDomain (freeProblem p) at hm
  rw [(OAI.HardSphere.hilbertJetEquiv p.N p.M).symm_apply_apply] at hm
  exact hm

theorem scalar_transport (p : Problem)
    (v : OAI.HardSphere.hilbertDomain p.N p.M (-1)) :
    scalar ((jetEquiv p.N p.M).symm (v : OAI.HardSphere.HilbertJet p.N p.M)) =
      (scalarEquiv p.N p.M).symm (OAI.HardSphere.scalarEmbedding p.N p.M (-1) v) := by
  rfl

end SFLean.Full.W.MGX054
