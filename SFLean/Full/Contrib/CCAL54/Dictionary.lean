module

public import SFLean.Full.Contrib.CCAL.Model

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.Contrib.CCAL54
open SFLean.Full.Thermal.Energy
open SFLean.Full.Operators
open SFLean.Full.Contrib.CCAL

/-- Euclidean compact smooth jets with an explicit choice of particle symmetry. -/
def euclideanSmoothCore (j : ℕ) (U : Set SFLean.Full.Operators.R3) (r : ℝ)
    (boson : Bool) : Set (ContainerJet j) :=
  {u | ∃ f : Ambient j → ℂ,
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
    tsupport f ⊆ containerAllowed j U r ∧
    (boson = true → ∀ (π : Equiv.Perm (Fin j)) X, f (ambientPermute π X) = f X) ∧
    ∃ hf : MemLp f 2 (ambientLaw j),
    ∃ hd : ∀ p, MemLp (ambientDerivative j f p) 2 (ambientLaw j),
      u = makeJet (hf.toLp f) (fun p => (hd p).toLp (ambientDerivative j f p))}

/-- The Euclidean Dirichlet graph closure; false retains every particle label. -/
def euclideanFormDomain (j : ℕ) (U : Set SFLean.Full.Operators.R3) (r : ℝ)
    (boson : Bool) : Set (ContainerJet j) := closure (euclideanSmoothCore j U r boson)

/-- The labelled dictionary with a labelled Euclidean target. -/
def LabelledContainerJetDictionaryStatementV3 : Prop :=
  ∀ (U : Set SFLean.Full.Operators.R3) (r : ℝ) (j : ℕ),
    IsOpen U → Bornology.IsBounded U →
    ∃ S : Scalar (.container (pointEquiv ⁻¹' U)) j ≃ₗᵢ[ℂ] ContainerL2 j,
    ∃ J : Jet (.container (pointEquiv ⁻¹' U)) j ≃L[ℂ] ContainerJet j,
      (∀ u, scalar (J u) = S u.1 ∧ SFLean.Full.Operators.kinetic (J u) =
        SFLean.Full.Thermal.Energy.kinetic u) ∧
      ∀ u, u ∈ formDomain (.container (pointEquiv ⁻¹' U)) r j univ false ↔
        J u ∈ euclideanFormDomain j U r false

/-- The symmetric dictionary, with the same symmetry on both sides. -/
def ContainerJetDictionaryStatementV3 : Prop :=
  ∀ (U : Set SFLean.Full.Operators.R3) (r : ℝ) (j : ℕ),
    IsOpen U → Bornology.IsBounded U →
    ∃ S : Scalar (.container (pointEquiv ⁻¹' U)) j ≃ₗᵢ[ℂ] ContainerL2 j,
    ∃ J : Jet (.container (pointEquiv ⁻¹' U)) j ≃L[ℂ] ContainerJet j,
      (∀ u, scalar (J u) = S u.1 ∧ SFLean.Full.Operators.kinetic (J u) =
        SFLean.Full.Thermal.Energy.kinetic u) ∧
      ∀ u, u ∈ formDomain (.container (pointEquiv ⁻¹' U)) r j univ true ↔
        J u ∈ containerFormDomain j U r

end SFLean.Full.Contrib.CCAL54
