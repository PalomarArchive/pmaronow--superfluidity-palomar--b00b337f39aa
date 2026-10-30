module

public import SFLean.Full.Contrib.CFD.Thermal
public import SFLean.W.DEDUP11.InsertionTrace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CFD22
open SFLean.Full.Thermal.Energy

/-- The finite-compression trace argument only needs the valid-parameter basis provider. -/
theorem FrameTraceStatement_of_deps
    (h : SFLean.Full.Contrib.CFD.WeakBasisStatement) :
    SFLean.Full.Contrib.CFD.FrameTraceStatement := by
  intro p hp j W f Cins Cframe hj hW hC hbound henergy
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
      have ht := SFLean.Full.W.DEDUP11.insertion_trace_family
        p hp.2.2.2.1 0 W hW f Cins Cframe hC.le hbound henergy u hmem hon
      simpa only [hvac, neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one,
        tsum_fintype, Fintype.sum_unique, mul_one, partition_vacuum] using ht
    · by_cases hsector : nonzeroSector p.geometry (radius p) n
      · obtain ⟨e, he⟩ := h p hp hp.1
        have hspec := he n (Nat.pos_of_ne_zero hn) hsector W hW
        rw [SFLean.Full.W.DEDUP11.partition_of_weak_basis
          hp.2.2.2.1 (Nat.pos_of_ne_zero hn) hsector e he W hW]
        exact SFLean.Full.W.DEDUP11.insertion_trace_family
          p hp.2.2.2.1 n W hW f Cins Cframe hC.le hbound henergy
          (e.vector n W) (fun k => (hspec.2.2.2.2 k).1) hspec.2.2.1
      · rw [SFLean.Full.W.ARM24.partition_zero_of_empty p hn hsector W, mul_zero]
        exact zero_le

end SFLean.Full.W.CFD22
