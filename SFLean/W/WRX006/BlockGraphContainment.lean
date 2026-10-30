module

public import SFLean.Full.Response.BlockOperatorNodes

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SFLean.Full.W.WRX006
open SFLean.Full.Operators SFLean.Full.Response

theorem twistedPair_sum_right {α : Type*} {N : ℕ} {L : Length}
    (ϑ : R3) (v : TorusJet N L) (s : Finset α) (u : α → TorusJet N L) :
    twistedPair ϑ v (∑ i ∈ s, u i) = ∑ i ∈ s, twistedPair ϑ v (u i) := by
  classical
  simp only [twistedPair, gradient, scalar, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.smul_sum, ← Finset.sum_add_distrib, inner_sum]
  exact Finset.sum_comm

theorem BlockGraphContainmentStatement_holds :
    SFLean.Full.Response.BlockGraphContainmentStatement := by
  intro hop N L a ha B _ hact ϑ
  obtain ⟨Q, hQ⟩ := (hop N L a ha ϑ).1.2.1
  obtain ⟨A, hA, hgraph⟩ := (hop N L a ha ϑ).2.1
  have hclosed : IsClosed (weakGraph (torusFormDomain N L a) (twistedPair ϑ)) := by
    rw [← hgraph]
    exact hA.isClosed
  apply closure_minimal ?_ hclosed
  rintro fg ⟨s, c, hf, hg⟩
  have hzero : (0 : TorusJet N L) ∈ torusFormDomain N L a := hQ ▸ Q.zero_mem
  have hmem (k : ℕ) : blockJet B k (c k) ∈ Q := by
    change blockJet B k (c k) ∈ (Q : Set _)
    rw [hQ]
    exact (hact k ϑ (c k) 0 hzero).1
  have hsum : (∑ k ∈ s, blockJet B k (c k)) ∈ torusFormDomain N L a := by
    rw [← hQ]
    exact Q.sum_mem (fun k _ => hmem k)
  refine ⟨∑ k ∈ s, blockJet B k (c k), hsum, ?_, ?_⟩
  · simpa only [scalar, WithLp.ofLp_sum, Finset.sum_apply, blockScalar] using hf.symm
  · intro v hv
    rw [twistedPair_sum_right]
    calc
      (∑ k ∈ s, twistedPair ϑ v (blockJet B k (c k))) =
          ∑ k ∈ s, inner ℂ (scalar v)
            (blockScalar B k ((blockHamiltonian B k ϑ).mulVec (c k))) :=
        Finset.sum_congr rfl (fun k _ => (hact k ϑ (c k) v hv).2)
      _ = inner ℂ (scalar v) (fg.2 : TorusL2 N L) := by rw [hg, inner_sum]

end SFLean.Full.W.WRX006
