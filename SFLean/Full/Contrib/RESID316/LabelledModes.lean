module

public import SFLean.Full.Contrib.RESID01.Occupation
public import SFLean.W.THW018.CarrierBasic

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace SFLean.Full.Contrib.RESID316
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID01

abbrev ProductMode (g : Geometry) (O : Set Point) (a : ℝ) (j : ℕ) :=
  Fin j → Mode g O a

def productModeEnergy {g : Geometry} {O : Set Point} {a : ℝ} {j : ℕ}
    (m : ProductMode g O a j) : ℝ :=
  ∑ i, (oneParticleLevel g O a (m i).val).toReal

/-- Labelled tensor weak eigenmodes, with completeness tested on the labelled
smooth core and the usual tensor permutation covariance. No symmetric vectors,
Parseval identity, or energy series is supplied by this node. -/
def LabelledTensorEigenmodesStatement : Prop :=
  ∀ a : ℝ, 0 < a → ∀ g, geometryValid g → ∀ O : Set Point,
    IsOpen O → pointLaw g (physicalRegion g ∩ O) ≠ ⊤ →
    ∀ j, 0 < j → ∃ v : ProductMode g O a j → Jet g j,
      Orthonormal ℂ (fun m => (v m).1) ∧
      (∀ m, v m ∈ formDomain g (-1) j O false) ∧
      (∀ m, ∀ u ∈ formDomain g (-1) j O false,
        (a : ℂ) * (∑ p, inner ℂ (u.2 p) ((v m).2 p)) =
          (productModeEnergy m : ℂ) * inner ℂ u.1 (v m).1) ∧
      (∀ u ∈ smoothCore g (-1) j O false,
        u.1 ∈ (Submodule.span ℂ (range (fun m => (v m).1))).topologicalClosure) ∧
      (∀ (π : Equiv.Perm (Fin j)) m,
        SFLean.Full.W.THW018.reindexScalar g j π.symm (v m).1 = (v (m ∘ π)).1)

end SFLean.Full.Contrib.RESID316
