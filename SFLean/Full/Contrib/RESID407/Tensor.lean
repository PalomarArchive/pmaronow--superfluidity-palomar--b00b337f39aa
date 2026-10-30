module

public import SFLean.Full.Contrib.RESID4.Native
public import SFLean.Full.Contrib.RESID202.Modes
public import SFLean.Full.Contrib.RESID323.Tensor

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace SFLean.Full.Contrib.RESID407
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID202
open SFLean.Full.Contrib.RESID323

def LocalComplete (g : Geometry) (O : Set Point) (v : ℕ → Jet g 1) : Prop :=
  ∀ z ∈ formDomain g 0 1 O true, z.1 ∈ closure
    (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g 1))

/-- The additive weak equation tested against the local smooth core. -/
def LocalTensorCoreTestingStatement : Prop :=
  ∀ g, geometryValid g → ∀ O : Set Point, IsOpen O →
    ∀ e : ℕ → ℝ, ∀ v : ℕ → Jet g 1, OneParticleModes g O e v →
    ∀ n m, ∀ u ∈ smoothCore g (-1) (n+1) O false,
      (∑ p, inner ℂ (u.2 p) ((productJet v n m).2 p)) =
        ((∑ i, e (m i) : ℝ) : ℂ) * inner ℂ u.1 (productJet v n m).1

/-- Local completeness of the ordered scalar tensor family. -/
def LocalTensorTotalStatement : Prop :=
  ∀ g, geometryValid g → ∀ O : Set Point, IsOpen O →
    ∀ e : ℕ → ℝ, ∀ v : ℕ → Jet g 1, OneParticleModes g O e v →
    LocalComplete g O v → ∀ n, ∀ u ∈ smoothCore g (-1) (n+1) O false,
      u.1 ∈ closure (Submodule.span ℂ (range (productScalar (fun k => (v k).1) n)) :
        Set (Scalar g (n+1)))

/-- Relabelling the tensor factors acts on the ordered scalar tensors. -/
def TensorPermutationStatement : Prop :=
  ∀ g, ∀ v : ℕ → Jet g 1, ∀ n (π : Equiv.Perm (Fin (n+1))) m,
    SFLean.Full.W.THW018.reindexScalar g (n+1) π.symm (productJet v n m).1 =
      (productJet v n (m ∘ π)).1

/-- A vanishing one-particle domain forces every free smooth scalar core
with a positive number of labels to vanish. -/
def ZeroLocalTensorCoreStatement : Prop :=
  ∀ g, geometryValid g → ∀ O : Set Point, IsOpen O →
    (∀ u ∈ formDomain g 0 1 O true, u = 0) →
    ∀ n, ∀ u ∈ smoothCore g (-1) (n+1) O false, u.1 = 0

end SFLean.Full.Contrib.RESID407
