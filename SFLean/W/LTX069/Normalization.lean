module

public import SFLean.Full.Torus.ScaledAssembly

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace SFLean.Full.W.LTX069

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem meanGain_zero {X : Type} [MeasurableSpace X]
    (Q : ProbabilityTheory.Kernel X X) (f : X → ℝ) :
    SFLean.Variance.meanGain 0 Q f = 0 := by
  simp [SFLean.Variance.meanGain, Measure.bind_zero_left]

theorem markedSlab_zero_of_partition_top (p : SlabParams)
    (h : partition p.N (side p) (r p) p.β = ⊤) : markedSlab p = 0 := by
  have hf : (p.N.factorial : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero p.N
  simp [markedSlab, ordinarySlab, h, ENNReal.mul_top hf,
    Measure.bind_zero_left]

theorem markedSlab_ne_zero_of_positive_gain (p : SlabParams)
    (Q : ProbabilityTheory.Kernel (Marked p) (Marked p))
    {g : ℝ} (hg : 0 < g)
    (hgain : g ≤ SFLean.Variance.meanGain (markedSlab p) Q (phi p)) :
    markedSlab p ≠ 0 := by
  intro hz
  rw [hz, meanGain_zero] at hgain
  exact (not_le_of_gt hg) hgain

theorem partition_ne_top_of_positive_gain (p : SlabParams)
    (Q : ProbabilityTheory.Kernel (Marked p) (Marked p))
    {g : ℝ} (hg : 0 < g)
    (hgain : g ≤ SFLean.Variance.meanGain (markedSlab p) Q (phi p)) :
    partition p.N (side p) (r p) p.β ≠ ⊤ :=
  fun ht => markedSlab_ne_zero_of_positive_gain p Q hg hgain
    (markedSlab_zero_of_partition_top p ht)

theorem allowed_nonempty_of_partition_ne_zero (N : ℕ) (L : Length) (a : ℝ)
    (β : Duration) (h : partition N L a β ≠ 0) : (allowed N L a).Nonempty := by
  by_contra hn
  have he : survives N L a = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hn ⟨x zeroTime, hx zeroTime⟩
  apply h
  simp [partition, rawBose, he]

theorem allowed_nonempty_of_positive_gain (p : SlabParams)
    (Q : ProbabilityTheory.Kernel (Marked p) (Marked p))
    {g : ℝ} (hg : 0 < g)
    (hgain : g ≤ SFLean.Variance.meanGain (markedSlab p) Q (phi p)) :
    (allowed p.N (side p) (r p)).Nonempty := by
  by_contra hn
  have he : survives p.N (side p) (r p) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hn ⟨x zeroTime, hx zeroTime⟩
  apply markedSlab_ne_zero_of_positive_gain p Q hg hgain
  simp [markedSlab, ordinarySlab, rawSlab, he, Measure.bind_zero_left]

end SFLean.Full.W.LTX069
