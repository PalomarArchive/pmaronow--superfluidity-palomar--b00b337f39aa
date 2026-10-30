module

public import SFLean.Full.Contrib.CC01.CFK.CoreLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open SFLean.Full.Defs SFLean.Full.Operators

namespace SFLean.Full.Contrib.CC01.CFK

open SFLean.Full.W.CC01.CFK

/-- The needed direction of the killed-process Dirichlet energy-domain identification. -/
def ContainerKilledEnergyDomainStatement : Prop :=
  ∀ N, 0 < N → ∀ U a (hU : IsOpen U) (hb : Bornology.IsBounded U),
    0 < a → (containerAllowed N U a).Nonempty →
    ∀ g : containerSpace N U a,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖g‖ ^ 2 - (inner ℂ g (transition N U a hU hb t g)).re ≤ C * t) →
      ∃ u : formSubmodule N U a, formEmbedding N U a u = g

end SFLean.Full.Contrib.CC01.CFK
