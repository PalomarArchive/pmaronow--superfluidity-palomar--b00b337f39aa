module

public import SFLean.W.ACAL21.Symmetry

@[expose] public section

noncomputable section
open scoped BigOperators Topology

namespace SFLean.Full.W.ACAL21
open Thermal.Energy
open Contrib.ACAL21

/-- The right marginal uses the same physical state with its basis indices exchanged. -/
def physicalTriple {g : Geometry} {n : ℕ}
    (middle : HilbertBasis (MiddleIndex n) ℂ (Scalar g n))
    (left : HilbertBasis (ℕ × MiddleIndex n) ℂ (Scalar g (n+1)))
    (full : HilbertBasis ((ℕ × MiddleIndex n) × ℕ) ℂ (Scalar g ((n+1)+1)))
    (ρ₀ : State g n) (ρ₁ : State g (n+1)) (ρ₂ : State g ((n+1)+1)) :
    Entropy.Triple ℕ (MiddleIndex n) ℕ where
  full := THX002.coordinateStateOperator full ρ₂
  middle := THX002.coordinateStateOperator middle ρ₀
  left := THX002.coordinateStateOperator left ρ₁
  right := THX002.coordinateStateOperator (reindexBasis left (Equiv.prodComm _ _)) ρ₁

theorem physicalTriple_density {g : Geometry} {n : ℕ}
    (middle : HilbertBasis (MiddleIndex n) ℂ (Scalar g n))
    (left : HilbertBasis (ℕ × MiddleIndex n) ℂ (Scalar g (n+1)))
    (full : HilbertBasis ((ℕ × MiddleIndex n) × ℕ) ℂ (Scalar g ((n+1)+1)))
    {ρ₀ : State g n} {ρ₁ : State g (n+1)} {ρ₂ : State g ((n+1)+1)}
    (h₀ : spectralStateValid ρ₀) (h₁ : spectralStateValid ρ₁)
    (h₂ : spectralStateValid ρ₂) :
    Entropy.TripleDensity (physicalTriple middle left full ρ₀ ρ₁ ρ₂) :=
  ⟨THX002.coordinateStateOperator_density full h₂,
    THX002.coordinateStateOperator_density middle h₀,
    THX002.coordinateStateOperator_density left h₁,
    THX002.coordinateStateOperator_density _ h₁⟩

theorem physicalTriple_finite {g : Geometry} {n : ℕ}
    (middle : HilbertBasis (MiddleIndex n) ℂ (Scalar g n))
    (left : HilbertBasis (ℕ × MiddleIndex n) ℂ (Scalar g (n+1)))
    (full : HilbertBasis ((ℕ × MiddleIndex n) × ℕ) ℂ (Scalar g ((n+1)+1)))
    {ρ₀ : State g n} {ρ₁ : State g (n+1)} {ρ₂ : State g ((n+1)+1)}
    (h₀ : spectralStateValid ρ₀) (h₁ : spectralStateValid ρ₁)
    (h₂ : spectralStateValid ρ₂) (hf₀ : finiteEntropy ρ₀)
    (hf₁ : finiteEntropy ρ₁) (hf₂ : finiteEntropy ρ₂) :
    Entropy.TripleFinite (physicalTriple middle left full ρ₀ ρ₁ ρ₂) :=
  ⟨THX002.coordinateStateOperator_finiteEntropy full h₂ hf₂,
    THX002.coordinateStateOperator_finiteEntropy middle h₀ hf₀,
    THX002.coordinateStateOperator_finiteEntropy left h₁ hf₁,
    THX002.coordinateStateOperator_finiteEntropy _ h₁ hf₁⟩

theorem physicalTriple_compatible {g : Geometry} {n : ℕ} {r : ℝ}
    (middle : HilbertBasis (MiddleIndex n) ℂ (Scalar g n))
    (left : HilbertBasis (ℕ × MiddleIndex n) ℂ (Scalar g (n+1)))
    (full : HilbertBasis ((ℕ × MiddleIndex n) × ℕ) ℂ (Scalar g ((n+1)+1)))
    {ρ₀ : State g n} {ρ₁ : State g (n+1)} {ρ₂ : State g ((n+1)+1)}
    (h₀ : spectralStateValid ρ₀) (h₁ : spectralStateValid ρ₁)
    (h₂ : stateValid r Set.univ ρ₂)
    (hleft : ∀ i j, statePair ρ₁ (left i) (left j) =
      ∑' c, statePair ρ₂ (full (i,c)) (full (j,c)))
    (hmiddle : ∀ i j, statePair ρ₀ (middle i) (middle j) =
      ∑' a, statePair ρ₁ (left (a,i)) (left (a,j)))
    (hswap : ∀ a b c, THW018.reindexScalar g ((n+1)+1) (lastSwap n)
      (full ((a,b),c)) = full ((c,b),a)) :
    Entropy.Compatible (physicalTriple middle left full ρ₀ ρ₁ ρ₂) := by
  have h₂s := THW016.stateValid_spectral h₂
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change inner ℂ _ (THX002.coordinateStateOperator left ρ₁ _) =
      ∑' c, inner ℂ _ (THX002.coordinateStateOperator full ρ₂ _)
    simp only [THX002.coordinateStateOperator_pair _ h₁,
      THX002.coordinateStateOperator_pair _ h₂s]
    exact hleft i j
  · intro i j
    change inner ℂ _ (THX002.coordinateStateOperator
      (reindexBasis left (Equiv.prodComm _ _)) ρ₁ _) =
      ∑' a, inner ℂ _ (THX002.coordinateStateOperator full ρ₂ _)
    simp only [THX002.coordinateStateOperator_pair _ h₁,
      THX002.coordinateStateOperator_pair _ h₂s, reindexBasis_apply]
    change statePair ρ₁ (left (i.2,i.1)) (left (j.2,j.1)) =
      ∑' a, statePair ρ₂ (full ((a,i.1),i.2)) (full ((a,j.1),j.2))
    rw [hleft]
    apply tsum_congr
    intro a
    have h := statePair_reindex h₂ (lastSwap n)
      (full ((a,i.1),i.2)) (full ((a,j.1),j.2))
    rw [hswap, hswap] at h
    exact h
  · intro i j
    change inner ℂ _ (THX002.coordinateStateOperator middle ρ₀ _) =
      ∑' a, inner ℂ _ (THX002.coordinateStateOperator left ρ₁ _)
    simp only [THX002.coordinateStateOperator_pair _ h₀,
      THX002.coordinateStateOperator_pair _ h₁]
    exact hmiddle i j

/-- The four operator entropies are the three physical entropies, with the middle
particle-number state occurring on both sides of the tensor decomposition. -/
theorem physicalTriple_entropy {g : Geometry} {n : ℕ}
    (middle : HilbertBasis (MiddleIndex n) ℂ (Scalar g n))
    (left : HilbertBasis (ℕ × MiddleIndex n) ℂ (Scalar g (n+1)))
    (full : HilbertBasis ((ℕ × MiddleIndex n) × ℕ) ℂ (Scalar g ((n+1)+1)))
    {ρ₀ : State g n} {ρ₁ : State g (n+1)} {ρ₂ : State g ((n+1)+1)}
    (h₀ : spectralStateValid ρ₀) (h₁ : spectralStateValid ρ₁)
    (h₂ : spectralStateValid ρ₂) (hf₀ : finiteEntropy ρ₀)
    (hf₁ : finiteEntropy ρ₁) (hf₂ : finiteEntropy ρ₂) :
    (fun k => Entropy.tripleEntropy (physicalTriple middle left full ρ₀ ρ₁ ρ₂) k) =
      ![entropy ρ₂, entropy ρ₀, entropy ρ₁, entropy ρ₁] := by
  funext k
  fin_cases k
  · exact THX002.coordinateStateOperator_entropy _ h₂ hf₂
  · exact THX002.coordinateStateOperator_entropy _ h₀ hf₀
  · exact THX002.coordinateStateOperator_entropy _ h₁ hf₁
  · exact THX002.coordinateStateOperator_entropy _ h₁ hf₁

end SFLean.Full.W.ACAL21
