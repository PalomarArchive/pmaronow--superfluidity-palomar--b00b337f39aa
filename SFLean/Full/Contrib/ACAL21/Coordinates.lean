module

public import SFLean.Full.Contrib.ACAL.Energy
public import SFLean.W.THX002.Coordinates
public import SFLean.W.THX002.Symmetry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.Contrib.ACAL21
open Thermal.Energy

abbrev MiddleIndex (n : ℕ) := Fin n → ℕ

def reindexBasis {g : Geometry} {j : ℕ} {I J : Type}
    (b : HilbertBasis I ℂ (Scalar g j)) (e : I ≃ J) :
    HilbertBasis J ℂ (Scalar g j) :=
  HilbertBasis.mk (b.orthonormal.comp e.symm e.symm.injective) (by
    rw [e.symm.surjective.range_comp, b.dense_span])

@[simp] theorem reindexBasis_apply {g : Geometry} {j : ℕ} {I J : Type}
    (b : HilbertBasis I ℂ (Scalar g j)) (e : I ≃ J) (i : J) :
    reindexBasis b e i = b (e.symm i) := by
  simp [reindexBasis]

/-- Product representatives on the explicitly named product configuration law. -/
def ProductRule {g : Geometry} {i k : ℕ} {I J : Type}
    (a : HilbertBasis I ℂ (Scalar g i)) (b : HilbertBasis J ℂ (Scalar g k))
    (c : HilbertBasis (I × J) ℂ (Scalar g (i+k))) : Prop :=
  ∀ q, (fun Z : Config i × Config k => c q (Fin.append Z.1 Z.2))
    =ᵐ[(configLaw g i).prod (configLaw g k)]
      (fun Z => a q.1 Z.1 * b q.2 Z.2)

def lastSwap (n : ℕ) : Equiv.Perm (Fin ((n+1)+1)) :=
  Equiv.swap ⟨n, by omega⟩ ⟨n+1, by omega⟩

/-- Ambient product bases, including the one-dimensional empty block. -/
def TensorBasesStatement : Prop :=
  ∀ g, geometryValid g → ∀ n : ℕ,
    ∃ (one : HilbertBasis ℕ ℂ (Scalar g 1))
      (middle : HilbertBasis (MiddleIndex n) ℂ (Scalar g n))
      (left : HilbertBasis (ℕ × MiddleIndex n) ℂ (Scalar g (n+1)))
      (full : HilbertBasis ((ℕ × MiddleIndex n) × ℕ) ℂ (Scalar g ((n+1)+1))),
      ProductRule middle one (reindexBasis left (Equiv.prodComm _ _)) ∧
      ProductRule left one full

/-- Iterated retention for the actual normalized spectral kernels. -/
def MarginalCompositionStatement : Prop :=
  ∀ (g : Geometry) (i k j : ℕ) (hi : i ≤ k) (hk : k ≤ j)
    (σ : State g j) (τ : State g k) (ρ : State g i),
    spectralStateValid σ → spectralStateValid τ → spectralStateValid ρ →
    coordinateMarginal (hi.trans hk) σ ρ → coordinateMarginal hk σ τ →
      coordinateMarginal hi τ ρ

/-- Retaining all but one coordinate agrees with the product-basis trace. -/
def ProductKernelTraceStatement : Prop :=
  ∀ (g : Geometry) (i : ℕ) (I J : Type) [Countable I] [Countable J]
    (a : HilbertBasis I ℂ (Scalar g i)) (b : HilbertBasis J ℂ (Scalar g 1))
    (c : HilbertBasis (I × J) ℂ (Scalar g (i+1))),
    ProductRule a b c → ∀ (σ : State g (i+1)) (ρ : State g i),
    spectralStateValid σ → spectralStateValid ρ →
    coordinateMarginal (Nat.le_add_right i 1) σ ρ →
      ∀ x y, statePair ρ (a x) (a y) =
        ∑' z, statePair σ (c (x,z)) (c (y,z))

end SFLean.Full.Contrib.ACAL21
