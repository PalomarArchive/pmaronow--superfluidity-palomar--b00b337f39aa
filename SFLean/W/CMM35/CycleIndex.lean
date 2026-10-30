module

public import SFLean.Full.Contrib.CMM.TraceLeaves
public import SFLean.W.AMM35.CycleWeights

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal

namespace SFLean.Full.W.CMM35
open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Slab

theorem auxiliaryTrace_ne_top (hheat : AuxiliaryHeatTraceStatement)
    (a : Application) (ha : a.Valid) (n : ℕ) (u : ℝ) (hu : 0 < u) :
    auxiliaryTrace a.q a.sites n u ≠ ⊤ := by
  obtain ⟨Ch, _, hCh⟩ := hheat
  rcases ha with ⟨_, hq, _, _, _, hA, hlattice, _, _⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hCh a.q hq a.sites n u hA hlattice hu)

theorem CycleIndexStatement_holds : SFLean.Full.Contrib.CMM.CycleIndexStatement := by
  intro hheat hcanonical a ha n J
  have hb : 0 < beta a.q := inv_pos.mpr ha.2.1.2.2.2.2.2.1
  have hfinite : ∀ i : ℕ, 0 < i →
      auxiliaryTrace a.q a.sites n ((i : ℝ) * beta a.q) ≠ ⊤ := by
    intro i hi
    exact auxiliaryTrace_ne_top hheat a ha n _
      (mul_pos (Nat.cast_pos.mpr hi) hb)
  have h := SFLean.Full.W.AMM35.damped_cycle_index J
    (fun i => auxiliaryTrace a.q a.sites n ((i : ℝ) * beta a.q)) hfinite
    (-beta a.q * gap a.constants a.q n / 2)
  have he (m : ℕ) :
      (-beta a.q * gap a.constants a.q n / 2) * ((m : ℝ) + 1) =
        -((m : ℝ) + 1) * beta a.q * gap a.constants a.q n / 2 := by
    ring
  rw [hcanonical a ha n J]
  simpa only [SFLean.Full.Contrib.AMM.cycleProduct,
    SFLean.Full.Contrib.AMM.coefficient, SFLean.Full.Contrib.AMM.cycleTerm,
    Nat.cast_add, Nat.cast_one, one_mul, he] using h

end SFLean.Full.W.CMM35
