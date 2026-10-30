module

public import SFLean.Full.Contrib.UFK.PeriodicZeroLeaves
public import SFLean.W.UFK.TimeInsertion

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK
open Contrib.UFK Contrib.BHYP Contrib.HFKA05

theorem PeriodicZero_of_leaves
    (hp : PeriodicZeroPairingStatement)
    (ha : PeriodicZeroCompositionStatement)
    (hc : PeriodicZeroContinuityStatement)
    (hs : PeriodicZeroSymmetryStatement)
    (hn : PeriodicZeroGrowthStatement)
    : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length) (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G),
      ∃ P : ℝ → Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ] Operators.physicalSpace (periodicFormDomain ι L G),
        KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P ∧ HeatEvolutionStatement P 0 ∧
        (∀ t, t ≤ 0 → P t = 1) := by
  intro ι _ _ L κ hκ G hG 
  obtain ⟨P, hpair, hz⟩ := hp ι L κ hκ G hG 
  exact ⟨P, hpair, ⟨hz 0 le_rfl, ha ι L κ hκ G hG  P hpair hz, hc ι L κ hκ G hG  P hpair hz, hs ι L κ hκ G hG  P hpair hz, hn ι L κ hκ G hG  P hpair hz⟩, hz⟩

end SFLean.Full.W.UFK
