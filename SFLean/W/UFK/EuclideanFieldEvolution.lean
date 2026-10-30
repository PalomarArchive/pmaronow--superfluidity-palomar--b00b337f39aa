module

public import SFLean.Full.Contrib.UFK.EuclideanFieldLeaves
public import SFLean.W.UFK.TimeInsertion

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK
open Contrib.UFK Contrib.BHYP Contrib.HFKA05

theorem EuclideanField_of_leaves
    (hp : EuclideanFieldPairingStatement)
    (ha : EuclideanFieldCompositionStatement)
    (hc : EuclideanFieldContinuityStatement)
    (hs : EuclideanFieldSymmetryStatement)
    (hn : EuclideanFieldGrowthStatement)
    : Contrib.HFKA05.EuclideanWeightedEvolutionStatement := by
  intro ι _ _ κ hκ G hG hzero V hV M hM hbound
  obtain ⟨P, hpair, hz⟩ := hp ι κ hκ G hG hzero V hV M hM hbound
  exact ⟨P, hpair, ⟨hz 0 le_rfl, ha ι κ hκ G hG hzero V hV M hM hbound P hpair hz, hc ι κ hκ G hG hzero V hV M hM hbound P hpair hz, hs ι κ hκ G hG hzero V hV M hM hbound P hpair hz, hn ι κ hκ G hG hzero V hV M hM hbound P hpair hz⟩⟩

end SFLean.Full.W.UFK
