module

public import SFLean.W.ARM09.MinmaxTransport
public import SFLean.W.ARM09.SplitTrace
public import SFLean.W.CC01.HalfTrace.SpectralTrace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM09
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.ARM

theorem SymmetricTraceStatement_holds : SFLean.Full.Contrib.ARM.SymmetricTraceStatement := by
  intro _ hb hs _ _ q hp _ _ j hne
  rw [fullTrace_eq_diagonal hb hs q hp j]
  by_cases hj : j = 0
  · subst j
    rw [partition_vacuum, vacuum_diagonal]
  · rw [partition_transport (energyParameters q) (SFLean.Full.Contrib.SUPT.length q)
      rfl hp.2.2.2.1 j hj]
    have htime : SFLean.Full.Thermal.Slab.duration q.T.val⁻¹ =
        SFLean.Full.Fix2.OP.duration q.T := by
      apply Subtype.ext
      simp only [SFLean.Full.Thermal.Slab.duration, ite_eq_left (inv_pos.mpr q.T.property),
        SFLean.Full.Fix2.OP.duration]
    rw [htime]
    exact CC01.TorusDiagonalTraceStatementV2_holds j (Nat.pos_of_ne_zero hj)
      (SFLean.Full.Contrib.SUPT.length q) (radius (energyParameters q)) q.T
      (div_pos hp.2.2.1 hp.2.2.2.2)
      (torusAllowed_nonempty _ _ j hp.1 hne)

end SFLean.Full.W.ARM09
