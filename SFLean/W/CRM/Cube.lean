module

public import SFLean.Full.Contrib.CRM.Cube
public import SFLean.W.THW009.ContainerRestriction

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CRM
open SFLean.Full.Contrib.CRM SFLean.Full.Thermal.Energy

theorem ContainingCubeStatement_holds :
    SFLean.Full.Contrib.CRM.ContainingCubeStatement := by
  intro U hU
  obtain ⟨c, l, _hl, hsub⟩ := SFLean.Full.W.THW009.bounded_subset_cube U hU
  let K : ℕ := max 100 ⌈l⌉₊
  have hK : l ≤ (K : ℝ) :=
    (Nat.le_ceil l).trans (by exact_mod_cast (le_max_right 100 ⌈l⌉₊))
  refine ⟨K, c, le_max_left _ _, ?_⟩
  intro x hx a
  exact ⟨(hsub hx a).1, (hsub hx a).2.trans (by linarith)⟩

theorem ContainerModesStatement_of_torus
    (h : SFLean.Full.Contrib.ARM.LowModesStatement) :
    SFLean.Full.Contrib.CRM.ContainerModesStatement := by
  obtain ⟨c, hc, hm⟩ := h
  refine ⟨c, hc, ?_⟩
  intro U hU
  obtain ⟨K, center, hK, hsub⟩ := ContainingCubeStatement_holds U hU.1.2.1
  let L : SFLean.Full.Defs.Paths.Length := ⟨K, by exact_mod_cast (show 0 < K by omega)⟩
  have hL : geometryValid (.torus L) := ⟨⟨K, hK, rfl⟩, pow_pos L.property 3⟩
  obtain ⟨modes, hlat, hcount⟩ := hm L hL
  exact ⟨L, modes, hL, ⟨center, hsub⟩, hlat, hcount⟩

end SFLean.Full.W.CRM
