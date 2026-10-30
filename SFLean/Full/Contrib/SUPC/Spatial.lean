module

public import SFLean.Full.Contrib.SUPC.Model

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.SUPC
open SFLean.Full.Challenge.V2.Stiffness SUPT

def jointBudget (z w : SpatialBudget) : SpatialBudget :=
  ⟨max z.alphaMin w.alphaMin, min z.ellMax w.ellMax,
    min z.bMax w.bMax, max z.closeCost w.closeCost⟩

theorem jointBudget_valid (z w : SpatialBudget) (hz : BudgetValid z) (hw : BudgetValid w) :
    BudgetValid (jointBudget z w) :=
  ⟨hz.1.trans (le_max_left _ _), lt_min hz.2.1 hw.2.1,
    lt_min hz.2.2.1 hw.2.2.1, hz.2.2.2.trans_le (le_max_left _ _)⟩

theorem jointBudget_compatible (z w : SpatialBudget) (s : SpatialData)
    (hs : BaseSpatial s) (h : Compatible (jointBudget z w) s) :
    Compatible z s ∧ Compatible w s := by
  have hb : 0 ≤ s.b^3 := by have hb := hs.1.2.2.2.2.2.1; positivity
  exact ⟨⟨(le_max_left _ _).trans h.1, h.2.1.trans (min_le_left _ _),
    h.2.2.1.trans (min_le_left _ _),
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hb).trans h.2.2.2⟩,
    ⟨(le_max_right _ _).trans h.1, h.2.1.trans (min_le_right _ _),
    h.2.2.1.trans (min_le_right _ _),
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hb).trans h.2.2.2⟩⟩

theorem goodSpatialC_exists : ∃ s, GoodSpatialC s := by
  obtain ⟨s, hs, hc⟩ := compatible_exists (jointBudget SUPT.selectedBudget selectedBudget)
    (jointBudget_valid _ _ SUPT.selectedBudget_valid selectedBudget_valid)
  obtain ⟨ht, hw⟩ := jointBudget_compatible _ _ s hs hc
  exact ⟨s, ⟨hs, ht⟩, hw⟩

theorem goodSpatialC_rates {s : SpatialData} (hs : GoodSpatialC s)
    (hcal : ∃ z, RateBudget z) : SpatialRates s :=
  (selectedBudget_rates hcal).2 s hs.1.1 hs.2

end SFLean.Full.Contrib.SUPC
