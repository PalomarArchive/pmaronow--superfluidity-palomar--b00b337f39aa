module

public import SFLean.W.DEDUP12.Permutation
public import SFLean.W.DEDUP12.BaseCases
public import SFLean.W.DEDUP12.Spectral

@[expose] public section

noncomputable section
open scoped ENNReal

namespace SFLean.Full.W.DEDUP12
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.DEDUP12

/-- The exact ACAL leaf, conditional on the three displayed kernel and trace
construction nodes. Its original three prerequisites remain inside the leaf. -/
theorem PositivePermutationStatement_of_residuals
    (hk : LabelledKernelStatement)
    (hs : SymmetricMinmaxTraceStatement)
    (hd : DistinguishedMinmaxTraceStatement) :
    SFLean.Full.Contrib.ACAL.PositivePermutationStatement := by
  intro hb hfk htr p hp j W f hj hW
  by_cases h1 : j = 1
  · subst j
    exact positivePermutation_one p W f
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hn : 1 ≤ n := by omega
  obtain ⟨h, hres, hpos⟩ := hk hb hfk p.geometry hp.1
  change distinguishedPartition p (n+1) W ≤
    ((n+1 : ℕ) : ℝ≥0∞) * partition p (n+1) W
  rw [hd htr p hp h hres hpos n hn W hW, hs htr p hp h hres hpos n hn W hW]
  exact oldLabelTrace_le p h n W

end SFLean.Full.W.DEDUP12
