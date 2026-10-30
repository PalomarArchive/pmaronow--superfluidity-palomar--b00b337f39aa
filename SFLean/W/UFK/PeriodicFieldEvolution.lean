module

public import SFLean.Full.Contrib.UFK.PeriodicFieldLeaves
public import SFLean.W.UFK.TimeInsertion

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK
open Contrib.UFK Contrib.BHYP Contrib.HFKA05

theorem PeriodicField_of_leaves
    (hp : PeriodicFieldPairingStatement)
    (ha : PeriodicFieldCompositionStatement)
    (hc : PeriodicFieldContinuityStatement)
    (hs : PeriodicFieldSymmetryStatement)
    (hn : PeriodicFieldGrowthStatement)
    : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length) (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G) (hzero : Contrib.HFKA.periodicZeroEnergy ι L κ G) (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M),
      ∃ P : ℝ → Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ] Operators.physicalSpace (periodicFormDomain ι L G),
        KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G) (periodicKernel ι L κ G V) P ∧ HeatEvolutionStatement P M ∧
        (∀ t, t ≤ 0 → P t = 1) := by
  intro ι _ _ L κ hκ G hG hzero V hV M hM hbound
  obtain ⟨P, hpair, hz⟩ := hp ι L κ hκ G hG hzero V hV M hM hbound
  exact ⟨P, hpair, ⟨hz 0 le_rfl, ha ι L κ hκ G hG hzero V hV M hM hbound P hpair hz, hc ι L κ hκ G hG hzero V hV M hM hbound P hpair hz, hs ι L κ hκ G hG hzero V hV M hM hbound P hpair hz, hn ι L κ hκ G hG hzero V hV M hM hbound P hpair hz⟩, hz⟩

end SFLean.Full.W.UFK
