module

public import SFLean.Full.Torus.Exposure

@[expose] public section

namespace SFLean.Full.W.LTX015

open SFLean.Full.Torus
open SFLean.Full.Defs.Paths

/-- Exposure records the original slot and path of a frozen row. -/
theorem expose_frozenRow (p : SlabParams) (z : Marked p) (i : Row p)
    (hi : i ∉ rows p (expose p z)) :
    (expose p z).2.2.2 i = Sum.inr (z.1.2.1.val i, pathOf p z.1 i) := by
  classical
  have hi' : i ∉ retained p z.2 := hi
  simp only [expose, ite_eq_right hi']

/-- Reading the frozen path from an exposure recovers the original path. -/
theorem frozenPath_expose (p : SlabParams) (z : Marked p) (i : Row p)
    (hi : i ∉ rows p (expose p z)) :
    frozenPath p (expose p z) i = pathOf p z.1 i := by
  simp only [frozenPath, expose_frozenRow p z i hi]

/-- Every compatible permutation preserves each frozen row's original slot. -/
theorem matchesFrozen_expose_apply (p : SlabParams) (z : Marked p)
    (π : Equiv.Perm (Row p)) (hm : matchesFrozen p (expose p z) π)
    (i : Row p) (hi : i ∉ rows p (expose p z)) : π i = z.1.2.1.val i :=
  hm i _ _ (expose_frozenRow p z i hi)

/-- Taking a row path after reconstruction recovers the supplied row path. -/
theorem pathOf_reconstruct (p : SlabParams) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (ω : Row p → RowPath p) (i : Row p) :
    pathOf p (reconstruct p E π ω).1 i = ω i := by
  rfl

/-- Frozen eligibility depends only on the exposed cuts, slot, and row path. -/
theorem FrozenEligibilityInvariantStatement_holds :
    SFLean.Full.Torus.FrozenEligibilityInvariantStatement := by
  intro p _ z _ π hm ω hw i hi
  have hπ := matchesFrozen_expose_apply p z π hm i hi
  have hpath : pathOf p (reconstruct p (expose p z) π ω).1 i =
      pathOf p z.1 i :=
    (pathOf_reconstruct p (expose p z) π ω i).trans
      ((hw i hi).trans (frozenPath_expose p z i hi))
  unfold eligible
  rw [hpath]
  simp only [reconstruct, expose, hπ]

end SFLean.Full.W.LTX015
