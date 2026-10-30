module

public import SFLean.Full.Operators.Foundation
public import OAI.Analysis.HardSphere.FormDomain.DirichletScalarInjective
public import OAI.Analysis.HardSphere.Fourier.FreeCompactForm

@[expose] public section

/-! Apache-2.0 OAI HardSphere comparison; this file is outside the Challenge vocabulary. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

def OAIAllowedEqualityStatement : Prop :=
  ∀ N L a, torusAllowed N L a = OAI.HardSphere.allowed N L a

theorem oaiAllowedEquality : OAIAllowedEqualityStatement := by
  intro N L a
  ext X
  constructor
  · intro h i j hij
    exact h i j (ne_of_lt hij)
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h i j hlt
    · have hh := h j i hgt
      simpa only [OAI.HardSphere.torusDistance, torusDistance, dist_comm] using hh

/-- The named law has precisely the donor's Lebesgue normalization. -/
def OAINamedLawStatement : Prop :=
  ∀ N L, torusLaw N L =
    (MeasureSpace.volume : Measure (OAI.HardSphere.Configuration N L))

def OAIIdentityTransport {N : ℕ} {L : Length}
    (e : TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L) : Prop :=
  ∀ f : TorusL2 N L, (e f : Configuration N L → ℂ) =ᵐ[torusLaw N L] f

def OAIScalarTransportStatement : Prop :=
  OAINamedLawStatement → ∀ N L,
    ∃ e : TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L, OAIIdentityTransport e

def oaiJetMap {N : ℕ} {L : Length}
    (e : TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L)
    (u : TorusJet N L) : OAI.HardSphere.Jet N L :=
  (e (scalar u), fun p => e (gradient u p))

/-- Symmetrizing the test approximants identifies closure with the donor's intersection. -/
def OAIFormDomainEqualityStatement : Prop :=
  OAINamedLawStatement → ∀ N L a,
    ∀ e : TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L,
      OAIIdentityTransport e →
      oaiJetMap e '' torusFormDomain N L a =
        (OAI.HardSphere.groundFormSubmodule N L a : Set (OAI.HardSphere.Jet N L))

def OAICompactTransferStatement : Prop :=
  OAINamedLawStatement → OAIScalarTransportStatement → OAIFormDomainEqualityStatement →
    TorusCompactEmbeddingStatement

def OAIInjectivityTransferStatement : Prop :=
  OAINamedLawStatement → OAIScalarTransportStatement → OAIFormDomainEqualityStatement →
    TorusScalarInjectiveStatement

theorem oaiInjectivityTransfer : OAIInjectivityTransferStatement := by
  intro hlaw htransport hdomain N L a u hu v hv hs
  obtain ⟨e, he⟩ := htransport hlaw N L
  have hmu : oaiJetMap e u ∈ OAI.HardSphere.groundFormSubmodule N L a := by
    change oaiJetMap e u ∈
      (OAI.HardSphere.groundFormSubmodule N L a : Set (OAI.HardSphere.Jet N L))
    rw [← hdomain hlaw N L a e he]
    exact ⟨u, hu, rfl⟩
  have hmv : oaiJetMap e v ∈ OAI.HardSphere.groundFormSubmodule N L a := by
    change oaiJetMap e v ∈
      (OAI.HardSphere.groundFormSubmodule N L a : Set (OAI.HardSphere.Jet N L))
    rw [← hdomain hlaw N L a e he]
    exact ⟨v, hv, rfl⟩
  have hj := OAI.HardSphere.dirichlet_scalar_injective
    (OAI.HardSphere.mem_groundFormSubmodule.mp hmu).1
    (OAI.HardSphere.mem_groundFormSubmodule.mp hmv).1 (congrArg e hs)
  apply (WithLp.ext_iff 2).mpr
  funext p
  cases p with
  | none => exact hs
  | some p => exact e.injective (congrArg (fun z => z.2 p) hj)

end SFLean.Full.Operators
