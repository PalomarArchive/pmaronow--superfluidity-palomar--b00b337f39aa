module

public import SFLean.W.DEDUP11.TraceFamily
public import SFLean.W.THX001.Minmax
public import SFLean.Full.Contrib.ACAL.Energy

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.DEDUP11
open SFLean.Full.Thermal.Energy

theorem partition_of_weak_basis {p : Parameters} {n : ℕ}
    (_hT : 0 < p.T) (hn : 0 < n) (hsector : nonzeroSector p.geometry (radius p) n)
    (e : SpectralWitness p.geometry) (he : WeakEigenbasisStatement p e)
    (W : Point → ℝ) (hW : boundedField W) :
    partition p n W = ∑' k, ENNReal.ofReal
      (Real.exp (-fieldEnergy W (e.vector n W k)/p.T)) := by
  have hspec := he n hn hsector W hW
  rw [partition, ite_eq_right (ne_of_gt hn)]
  apply tsum_congr
  intro k
  rw [SFLean.Full.W.THX001.MinmaxIdentificationStatement_holds p e he n hn hsector W hW k]
  have henergy := SFLean.Full.W.ARM24.energy_of_weak (hspec.2.2.1.norm_eq_one k)
    ((hspec.2.2.2.2 k).2 _ (hspec.2.2.2.2 k).1)
  simp only [heatWeight, EReal.coe_ne_top, EReal.coe_ne_bot, ↓reduceIte,
    EReal.toReal_coe, henergy]

theorem InsertionTraceStatement_holds : SFLean.Full.Contrib.ACAL.InsertionTraceStatement := by
  intro hweak p hp j W f Cins Cframe hj hW hC hbound henergy
  cases j with
  | zero => omega
  | succ n =>
    unfold InsertionFrameTraceStatement
    change ENNReal.ofReal (f.frequencies.card : ℝ) *
      ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T)) * partition p n W ≤
        ENNReal.ofReal Cframe * distinguishedPartition p (n+1) W
    by_cases hn : n = 0
    · subst n
      let u : Unit → Jet p.geometry 0 := fun _ => SFLean.Full.W.THW025.vacuumJet _
      have hon : Orthonormal ℂ (fun i => (u i).1) := by
        apply orthonormal_subsingleton_iff.mpr
        intro i
        exact SFLean.Full.W.THW025.vacuumJet_norm _
      have hmem (i : Unit) : u i ∈ formDomain p.geometry (radius p) 0 univ true :=
        SFLean.Full.W.THW025.vacuumJet_formDomain _ _ _ _
      have hvac (i : Unit) : fieldEnergy W (u i) = 0 := by
        simp [fieldEnergy, potential, particleSum, SFLean.Full.W.THW025.kinetic_zero]
      have h := insertion_trace_family p hp.2.2.2.1 0 W hW f Cins Cframe hC.le
        hbound henergy u hmem hon
      simpa only [hvac, neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one,
        tsum_fintype, Fintype.sum_unique, mul_one, partition_vacuum] using h
    · by_cases hsector : nonzeroSector p.geometry (radius p) n
      · obtain ⟨e, he⟩ := hweak p hp.1
        have hspec := he n (Nat.pos_of_ne_zero hn) hsector W hW
        rw [partition_of_weak_basis hp.2.2.2.1 (Nat.pos_of_ne_zero hn) hsector e he W hW]
        exact insertion_trace_family p hp.2.2.2.1 n W hW f Cins Cframe hC.le
          hbound henergy (e.vector n W) (fun k => (hspec.2.2.2.2 k).1) hspec.2.2.1
      · rw [SFLean.Full.W.ARM24.partition_zero_of_empty p hn hsector W, mul_zero]
        exact zero_le

end SFLean.Full.W.DEDUP11
