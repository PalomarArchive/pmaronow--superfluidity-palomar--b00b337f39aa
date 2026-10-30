module

public import SFLean.Full.Normal.BridgeNodes

@[expose] public section

/-! CYC works with path masses; insertion works with operator heat traces. -/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace SFLean.Full.Normal
open SFLean.Full.Defs.Paths

def pathGas (C : CycleMap) : SFLean.Normal.TorusGas :=
  { gas C with Z := fun N L a β =>
      (partition N (lengthOfReal L) a (durationOfReal β)).toReal }

def PathCycleInequalityStatement (C : CycleMap) : Prop :=
  SFLean.Normal.Lemma42Statement (pathGas C)

theorem path_partition_real (htrace : PathTraceStatement) (N : ℕ) (L : Length)
    (a β : ℝ) (ha : 0 < a) (hβ : 0 < β) (hne : (allowed N L a).Nonempty) :
    canonicalZ N L a β = (partition N L a (durationOfReal β)).toReal := by
  have hv : (durationOfReal β).val = β := by simp [durationOfReal, hβ]
  unfold canonicalZ
  calc
    (canonicalHeat N L a β).toReal = (canonicalHeat N L a (durationOfReal β).val).toReal := by rw [hv]
    _ = (partition N L a (durationOfReal β)).toReal :=
      congrArg ENNReal.toReal (htrace N L a (durationOfReal β) ha hne)

/-- The trace/path identification is used for every smaller-particle numerator, including zero. -/
theorem cycles_rebase (C : CycleMap) (htrace : PathTraceStatement)
    (hcycles : PathCycleInequalityStatement C) : L4CycleInequalityStatement C := by
  intro N L a β hstd F hF
  have hh := hcycles N L a β hstd F hF
  have hZ : ∀ m : ℕ, m ≤ N → (gas C).Z m L a β = (pathGas C).Z m L a β := by
    intro m hm
    exact path_partition_real htrace m (lengthOfReal L) a β hstd.2.2.1 hstd.2.2.2.1
      (domain_mono C N m L a hm hstd.2.2.2.2)
  refine hh.trans_eq ?_
  apply Finset.sum_congr rfl
  intro m _hm
  rw [← hZ (N - m) (Nat.sub_le _ _), ← hZ N le_rfl]
  rfl

end SFLean.Full.Normal
