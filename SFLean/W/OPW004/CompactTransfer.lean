module

public import SFLean.Full.Defs.Operators.OAIBridge

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.OPW004

open SFLean.Full.Operators

def jetTransport {N : ℕ} {L : Length}
    (e : TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L) :
    TorusJet N L ≃ₗᵢ[ℂ] OAI.HardSphere.HilbertJet N L :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => e)

def jetComparison {N : ℕ} {L : Length}
    (e : TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L) :
    TorusJet N L ≃L[ℂ] OAI.HardSphere.Jet N L :=
  (jetTransport e).toContinuousLinearEquiv.trans (OAI.HardSphere.hilbertJetEquiv N L)

theorem jetComparison_apply {N : ℕ} {L : Length}
    (e : TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L) (u : TorusJet N L) :
    jetComparison e u = oaiJetMap e u := rfl

def transportedFormSubmodule {N : ℕ} {L : Length}
    (e : TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L) (a : ℝ) :
    Submodule ℂ (TorusJet N L) :=
  (OAI.HardSphere.groundFormSubmodule N L a).comap (jetComparison e).toLinearMap

theorem transportedFormSubmodule_eq {N : ℕ} {L : Length} {a : ℝ}
    (e : TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L)
    (hdomain : oaiJetMap e '' torusFormDomain N L a =
      (OAI.HardSphere.groundFormSubmodule N L a : Set (OAI.HardSphere.Jet N L))) :
    (transportedFormSubmodule e a : Set (TorusJet N L)) = torusFormDomain N L a := by
  change jetComparison e ⁻¹'
    (OAI.HardSphere.groundFormSubmodule N L a : Set (OAI.HardSphere.Jet N L)) = _
  rw [← hdomain]
  exact Set.preimage_image_eq _ (jetComparison e).injective

def donorDomainMap {N : ℕ} {L : Length}
    (e : TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L) (a : ℝ) :
    transportedFormSubmodule e a →L[ℂ] OAI.HardSphere.hilbertDomain N L a := by
  refine ((jetTransport e).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (transportedFormSubmodule e a).subtypeL).codRestrict
      (OAI.HardSphere.hilbertDomain N L a) ?_
  intro u
  change jetComparison e (u : TorusJet N L) ∈ OAI.HardSphere.dirichletSubmodule N L a
  exact (show jetComparison e (u : TorusJet N L) ∈
    OAI.HardSphere.groundFormSubmodule N L a from u.property).1

theorem scalarEmbedding_factorization {N : ℕ} {L : Length}
    (e : TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L) (a : ℝ) :
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => TorusL2 N L) none).comp
        (transportedFormSubmodule e a).subtypeL =
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((OAI.HardSphere.scalarEmbedding N L a).comp (donorDomainMap e a)) := by
  apply ContinuousLinearMap.ext
  intro u
  exact (e.symm_apply_apply (scalar (u : TorusJet N L))).symm

theorem OAICompactTransferStatement_holds : OAICompactTransferStatement := by
  intro hlaw htransport hdomain N L a ha
  obtain ⟨e, he⟩ := htransport hlaw N L
  refine ⟨transportedFormSubmodule e a,
    transportedFormSubmodule_eq e (hdomain hlaw N L a e he), ?_⟩
  rw [scalarEmbedding_factorization]
  exact ((OAI.HardSphere.scalarEmbedding_compact N L ha).comp_clm
    (donorDomainMap e a)).clm_comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap

end SFLean.Full.W.OPW004
