module

public import SFLean.Full.Contrib.CC01.CFK.Leaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped Topology

namespace SFLean.Full.Contrib.CC01.CFK

open SFLean.Full.W.CC01.CFK

def ContainerLaplaceLiftStatement : Prop :=
  ∀ N, 0 < N → ∀ U a (hU : IsOpen U) (hb : Bornology.IsBounded U),
    0 < a → (containerAllowed N U a).Nonempty →
    ∀ f : containerSpace N U a, ∃ u : formSubmodule N U a,
      formEmbedding N U a u = OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f

/-- Form-domain membership is needed only for compact smooth input data. -/
def ContainerCoreLaplaceLiftStatement : Prop :=
  ∀ N, 0 < N → ∀ U a (hU : IsOpen U) (hb : Bornology.IsBounded U),
    0 < a → (containerAllowed N U a).Nonempty →
    ∀ v : formSubmodule N U a, (v : ContainerJet N) ∈ containerSmoothJets N U a →
    ∃ u : formSubmodule N U a,
      formEmbedding N U a u = OAI.HardSphere.semigroupLaplace (transition N U a hU hb)
        (formEmbedding N U a v)

/-- Only a scalar derivative against vectors in the form domain is required. -/
def ContainerSmoothWeakGeneratorStatement : Prop :=
  ∀ N, 0 < N → ∀ U a (hU : IsOpen U) (hb : Bornology.IsBounded U),
    0 < a → (containerAllowed N U a).Nonempty →
    ∀ v : formSubmodule N U a, (v : ContainerJet N) ∈ containerSmoothJets N U a →
    ∀ u : formSubmodule N U a,
      Tendsto (fun n : ℕ => inner ℂ
        ((((1 / ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) •
          (formEmbedding N U a v - transition N U a hU hb (1 / ((n : ℝ) + 1))
            (formEmbedding N U a v)))
        (formEmbedding N U a u)) atTop
        (𝓝 (kineticPair (v : ContainerJet N) (u : ContainerJet N)))

/-- The generator on the symmetric compact smooth form core, with its kinetic pairing. -/
def ContainerSmoothGeneratorStatement : Prop :=
  ∀ N, 0 < N → ∀ U a (hU : IsOpen U) (hb : Bornology.IsBounded U),
    0 < a → (containerAllowed N U a).Nonempty →
    ∀ v : formSubmodule N U a, (v : ContainerJet N) ∈ containerSmoothJets N U a →
    ∃ w : containerSpace N U a,
      (∀ u : formSubmodule N U a,
        kineticPair (v : ContainerJet N) (u : ContainerJet N) =
          inner ℂ w (formEmbedding N U a u)) ∧
      Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) •
        (formEmbedding N U a v - transition N U a hU hb (1 / ((n : ℝ) + 1))
          (formEmbedding N U a v))) atTop (𝓝 w)

end SFLean.Full.Contrib.CC01.CFK
