module

public import SFLean.W.LTX013.Mass
public import SFLean.W.LTX013.Packing
public import SFLean.W.SLW032.Normalizer

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX013
open SFLean.Full.Defs.Paths SFLean.Full.Torus

attribute [local irreducible] ordinarySlab rawSlab partition side r

theorem slab_partition_bounds (p : SlabParams) (hs : standing p) :
    partition p.N (side p) (r p) p.β ≠ 0 ∧
      partition p.N (side p) (r p) p.β ≠ ⊤ := by
  have hstd : SFLean.Full.Slabs.TorusStanding p.N (side p) (r p) :=
    ⟨hs.2.1, standing_r_pos p hs, standing_allowed_nonempty p hs⟩
  exact ⟨SFLean.Full.W.SLW032.NormalizerPositiveStatement_holds.1 p.N (side p) (r p) hstd p.β,
    SFLean.Full.W.SLW032.NormalizerFiniteStatement_holds.1 p.N (side p) (r p) hstd p.β⟩

theorem ordinarySlab_probability (p : SlabParams) (hs : standing p) :
    IsProbabilityMeasure (ordinarySlab p) := by
  obtain ⟨hzero, hfinite⟩ := slab_partition_bounds p hs
  constructor
  rw [ordinarySlab, Measure.smul_apply, smul_eq_mul, rawSlab_univ, slab_add_rest p hs]
  exact ENNReal.inv_mul_cancel
    (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero p.N) hzero)
    (ENNReal.mul_ne_top (by simp) hfinite)

theorem SlabProbabilityStatement_holds : SFLean.Full.Torus.SlabProbabilityStatement := by
  intro p hs
  have hp := ordinarySlab_probability p hs
  exact ⟨hp, markedSlab_probability p hp, markedSlab_selected p⟩

end SFLean.Full.W.LTX013
