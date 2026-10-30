module

public import SFLean.Full.Contrib.AMM.TraceLeaves
public import SFLean.W.AMM35.CycleWeights

@[expose] public section

noncomputable section
open Classical
open scoped BigOperators ENNReal

namespace SFLean.Full.W.AMM35
open SFLean.Full.Contrib
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Slab

theorem auxiliaryTrace_ne_top (hheat : AuxiliaryHeatTraceStatement)
    (a : Application) (ha : a.Valid) (n : ℕ) (u : ℝ) (hu : 0 < u) :
    auxiliaryTrace (SUPT.native a.q) (sites a.q a.A) n u ≠ ⊤ := by
  obtain ⟨Ch, _, hCh⟩ := hheat
  rcases ha.2.2 with ⟨_, hq, _, _, _, hA, hlattice, _, _⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hCh a.q hq (sites a.q a.A) n u hA hlattice hu)

theorem CycleIndexStatement_holds : SFLean.Full.Contrib.AMM.CycleIndexStatement := by
  intro hheat hcanonical a ha n J
  have hb : 0 < beta (SUPT.native a.q) := by
    exact inv_pos.mpr ha.2.2.2.1.2.2.2.2.2.1
  have hfinite : ∀ i : ℕ, 0 < i →
      auxiliaryTrace (SUPT.native a.q) (sites a.q a.A) n
        ((i : ℝ) * beta (SUPT.native a.q)) ≠ ⊤ := by
    intro i hi
    exact auxiliaryTrace_ne_top hheat a ha n _ (mul_pos (Nat.cast_pos.mpr hi) hb)
  have h := damped_cycle_index J
    (fun i => auxiliaryTrace (SUPT.native a.q) (sites a.q a.A) n
      ((i : ℝ) * beta (SUPT.native a.q))) hfinite
    (-beta (SUPT.native a.q) * gap a.k (SUPT.native a.q) n / 2)
  have he (m : ℕ) :
      (-beta (SUPT.native a.q) * gap a.k (SUPT.native a.q) n / 2) * ((m : ℝ) + 1) =
        -((m : ℝ) + 1) * beta (SUPT.native a.q) * gap a.k (SUPT.native a.q) n / 2 := by
    ring
  rw [hcanonical a ha n J]
  simpa only [cycleProduct, coefficient, cycleTerm, Nat.cast_add, Nat.cast_one, one_mul, he]
    using h

end SFLean.Full.W.AMM35
