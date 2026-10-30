module

public import SFLean.Full.Normal.TraceComparison
public import SFLean.Full.Operators.Fix.Reuse.OPW011.InfiniteDimension

@[expose] public section

noncomputable section
open Set

namespace SFLean.Full.W.NIX013
open SFLean.Full.Operators SFLean.Full.Normal

theorem torusSmoothJets_subset_distinguishedSmoothJets (n : ℕ) (L : Length) (a : ℝ) :
    torusSmoothJets (n + 1) L a ⊆ distinguishedSmoothJets n L a := by
  rintro u ⟨f, hs, hc, ht, hp, hf, hg, rfl⟩
  refine ⟨f, hs, hc, ht, ?_, hf, hg, rfl⟩
  intro σ Z
  rw [← fixFirst_permute σ Z]
  exact hp (fixFirst σ) Z

theorem torusFormDomain_subset_distinguishedDomain (n : ℕ) (L : Length) (a : ℝ) :
    torusFormDomain (n + 1) L a ⊆ distinguishedDomain n L a :=
  closure_mono (torusSmoothJets_subset_distinguishedSmoothJets n L a)

theorem DistinguishedCarrierStatement_holds :
    SFLean.Full.Normal.DistinguishedCarrierStatement := by
  intro n L a ha hne k
  obtain ⟨E, hfinite, hrank, hdomain, hinjective⟩ :=
    SFLean.Full.Operators.Fix.Reuse.OPW011.TorusInfiniteDimensionStatement_holds
      (n + 1) (Nat.succ_pos n) L a ha hne k
  exact ⟨E, hfinite, hrank,
    hdomain.trans (torusFormDomain_subset_distinguishedDomain n L a), hinjective⟩

end SFLean.Full.W.NIX013
