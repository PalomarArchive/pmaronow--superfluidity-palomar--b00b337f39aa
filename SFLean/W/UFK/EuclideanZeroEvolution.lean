module

public import SFLean.Full.Contrib.UFK.EuclideanZeroLeaves
public import SFLean.W.HFKA02.Energy

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK
open Contrib.UFK Contrib.BHYP Contrib.HFKA05

theorem EuclideanZero_of_leaves
    (hp : EuclideanZeroPairingStatement)
    (ha : EuclideanZeroCompositionStatement)
    (hc : EuclideanZeroContinuityStatement)
    (hs : EuclideanZeroSymmetryStatement)
    (hn : EuclideanZeroGrowthStatement)
    : Contrib.HFKA02.KernelSemigroupExistenceStatement := by
  intro ι _ _ G hG hb 
  obtain ⟨P, hpair, hz⟩ := hp ι G hG hb 
  refine ⟨P, hpair, hz 0 le_rfl, ha ι G hG hb  P hpair hz,
    hc ι G hG hb  P hpair hz, ?_, ?_⟩
  · intro t
    by_cases ht : 0 ≤ t
    · exact hs ι G hG hb  P hpair hz t ht
    · rw [hz t (le_of_not_ge ht)]
      simpa only [hz 0 le_rfl] using hs ι G hG hb P hpair hz 0 (le_refl 0)
  · intro t ht g
    simpa only [zero_mul, Real.exp_zero, one_mul] using hn ι G hG hb  P hpair hz t ht g

end SFLean.Full.W.UFK
