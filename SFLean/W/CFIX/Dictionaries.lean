module

public import SFLean.Full.Contrib.CFIX.Model
public import SFLean.W.CCAL54.Core

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CFIX
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib

theorem ContainerJetDictionaryStatementV3_holds : CFIX.ContainerJetDictionaryStatementV3 :=
  SFLean.Full.W.CCAL54.ContainerJetDictionaryStatementV3_holds

theorem LabelledContainerJetDictionaryStatementV3_holds :
    CFIX.LabelledContainerJetDictionaryStatementV3 :=
  SFLean.Full.W.CCAL54.LabelledContainerJetDictionaryStatementV3_holds

theorem scalarTransport_rep (j : ℕ) (f : Scalar (.container univ) j) :
    ∀ᵐ Z ∂SFLean.Full.Operators.ambientLaw j,
      SFLean.Full.W.CCAL54.scalarTransport j f Z = f (fun i c => Z (i,c)) :=
  Lp.coeFn_compMeasurePreserving f (SFLean.Full.W.CCAL54.ambient_symm_preserving j)

theorem ContainerCoordinateDictionaryStatementV3_holds :
    CFIX.ContainerCoordinateDictionaryStatementV3 := by
  intro U r j boson
  refine ⟨SFLean.Full.W.CCAL54.scalarTransport j, SFLean.Full.W.CCAL54.jetTransport j,
    scalarTransport_rep j, ?_, ?_, ?_⟩
  · intro u
    exact ⟨SFLean.Full.W.CCAL54.jetTransport_scalar j u,
      SFLean.Full.W.CCAL54.jetTransport_gradient j u,
      SFLean.Full.W.CCAL54.jetTransport_kinetic j u⟩
  · intro u
    rw [← SFLean.Full.W.CCAL54.jetTransport_core]
    exact (SFLean.Full.W.CCAL54.jetTransport j).injective.mem_set_image.symm
  · exact SFLean.Full.W.CCAL54.jetTransport_mem_domain j U r boson

theorem euclideanSmoothCore_false (j : ℕ) (U : Set SFLean.Full.Operators.R3) (r : ℝ) :
    CCAL54.euclideanSmoothCore j U r false =
      BHYP.euclideanSmoothJets (Direction j) (SFLean.Full.Operators.containerAllowed j U r) := by
  simp only [CCAL54.euclideanSmoothCore, BHYP.euclideanSmoothJets, Bool.false_eq_true,
    false_implies, true_and]
  rfl

theorem euclideanFormDomain_false (j : ℕ) (U : Set SFLean.Full.Operators.R3) (r : ℝ) :
    CCAL54.euclideanFormDomain j U r false =
      BHYP.euclideanFormDomain (Direction j) (SFLean.Full.Operators.containerAllowed j U r) := by
  exact congrArg closure (euclideanSmoothCore_false j U r)

theorem LabelledFoundationDictionaryStatementV3_holds :
    CFIX.LabelledFoundationDictionaryStatementV3 := by
  intro U r j
  obtain ⟨S, J, hS, hJ, _, hD⟩ := ContainerCoordinateDictionaryStatementV3_holds U r j false
  refine ⟨S, J, hS, hJ, ?_⟩
  intro u
  rw [← euclideanFormDomain_false]
  exact hD u

end SFLean.Full.W.CFIX
