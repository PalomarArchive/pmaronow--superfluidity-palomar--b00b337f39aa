module

public import SFLean.W.CC01.CFK.Transition
public import SFLean.W.CC01.CFK.Resolvent

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped Topology

namespace SFLean.Full.Contrib.CC01.CFK

open SFLean.Full.W.CC01.CFK

def ContainerSemigroupStatement : Prop :=
  ∀ N, 0 < N → ∀ U a (hU : IsOpen U) (hb : Bornology.IsBounded U),
    0 < a → (containerAllowed N U a).Nonempty →
    ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      transition N U a hU hb (s + t) =
        (transition N U a hU hb s).comp (transition N U a hU hb t)

def ContainerClampedContinuityStatement : Prop :=
  ∀ N, 0 < N → ∀ U a (hU : IsOpen U) (hb : Bornology.IsBounded U),
    0 < a → (containerAllowed N U a).Nonempty →
    ∀ f : containerSpace N U a,
      Continuous (fun t : ℝ => transition N U a hU hb (max 0 t) f)

def ContainerZeroContinuityStatement : Prop :=
  ∀ N, 0 < N → ∀ U a (hU : IsOpen U) (hb : Bornology.IsBounded U),
    0 < a → (containerAllowed N U a).Nonempty →
    ∀ f : containerSpace N U a,
      Tendsto (fun t : ℝ => transition N U a hU hb t f) (𝓝 0) (𝓝 f)

def ContainerContractionStatement : Prop :=
  ∀ N, 0 < N → ∀ U a (hU : IsOpen U) (hb : Bornology.IsBounded U),
    0 < a → (containerAllowed N U a).Nonempty →
    ∀ t : ℝ, 0 ≤ t → ∀ f : containerSpace N U a,
      ‖transition N U a hU hb t f‖ ≤ ‖f‖

def ContainerSelfAdjointStatement : Prop :=
  ∀ N, 0 < N → ∀ U a (hU : IsOpen U) (hb : Bornology.IsBounded U),
    0 < a → (containerAllowed N U a).Nonempty →
    ∀ t : ℝ, IsSelfAdjoint (transition N U a hU hb t)

/-- Under continuity and contraction, OAI proves integrability of this Laplace integrand. -/
def ContainerLaplaceResolventStatement : Prop :=
  ∀ N, 0 < N → ∀ U a (hU : IsOpen U) (hb : Bornology.IsBounded U),
    0 < a → (containerAllowed N U a).Nonempty →
    ∀ f : containerSpace N U a,
      OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f = formResolvent N U a f

def ContainerLaplaceWeakStatement : Prop :=
  ∀ N, 0 < N → ∀ U a (hU : IsOpen U) (hb : Bornology.IsBounded U),
    0 < a → (containerAllowed N U a).Nonempty →
    ∀ f : containerSpace N U a, ∃ u : formSubmodule N U a,
      formEmbedding N U a u = OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f ∧
      ∀ v : formSubmodule N U a,
        kineticPair (v : ContainerJet N) (u : ContainerJet N) +
          inner ℂ (scalar (v : ContainerJet N)) (scalar (u : ContainerJet N)) =
            inner ℂ (scalar (v : ContainerJet N)) (f : ContainerL2 N)

end SFLean.Full.Contrib.CC01.CFK
