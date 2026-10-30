module

public import SFLean.Full.Contrib.CC01.CFK.EnergyDomain
public import SFLean.W.CC01.CFK.BufferedExhaustion

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open SFLean.Full.Defs SFLean.Full.Operators

namespace SFLean.Full.Contrib.CC01.CFK

open SFLean.Full.W.CC01.CFK

/-- Uniform free graph lifts at arbitrary scalar accuracy, supported in interior buffers. -/
def ContainerBufferedEnergyApproximationStatement : Prop :=
  ∀ N, 0 < N → ∀ U a (hU : IsOpen U) (hb : Bornology.IsBounded U),
    0 < a → (containerAllowed N U a).Nonempty →
    ∀ g : containerSpace N U a,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖g‖ ^ 2 - (inner ℂ g (transition N U a hU hb t g)).re ≤ C * t) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε →
        ∃ (m : ℕ) (u : ContainerJet N),
          u ∈ containerFormDomain N Set.univ (-1) ∧
          (∀ᵐ X ∂ambientLaw N, X ∉ containerBuffer N U a m → scalar u X = 0) ∧
          ‖u‖ ≤ B ∧ ‖scalar u - (g : ContainerL2 N)‖ < ε

end SFLean.Full.Contrib.CC01.CFK
