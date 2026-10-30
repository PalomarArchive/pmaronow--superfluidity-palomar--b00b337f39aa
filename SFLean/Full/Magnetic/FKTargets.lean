module

public import SFLean.Full.Magnetic.FormNodes

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic

def N15UniquenessStatement : Prop :=
  ∀ p, SemigroupPackage p → ResolventSpec p (resolvent p) →
    (∀ f, laplace p f = resolvent p f) → ∀ t : ℝ, 0 < t →
      shiftedTransition p t = realCfc (heatScalar t) (resolvent p)

def RegularFKStatement : Prop := ∀ p, Regular p → FeynmanKacAt p

def MagneticFKStatement : Prop := ∀ p, Valid p → FeynmanKacAt p

def G1bStatement : Prop :=
  ∀ p, Valid p → p.N = 1 → p.potential = 0 →
    ResolventSpec p (resolvent p) ∧ GeneratorAt p ∧
      (∀ f, ∃ u ∈ formDomain p, SFLean.Full.Operators.scalar u = laplace p f) ∧ FeynmanKacAt p

def G1Statement : Prop :=
  ∀ p, Valid p → p.N = 1 → p.potential = 0 → FeynmanKacAt p

def CorePackageStatement : Prop := R0Statement ∧ G1aStatement ∧ G1bStatement ∧ MagneticFKStatement

end SFLean.Full.Magnetic
