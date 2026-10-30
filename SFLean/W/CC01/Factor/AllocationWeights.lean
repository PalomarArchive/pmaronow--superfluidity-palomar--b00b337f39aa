module

public import SFLean.W.LNX034.Allocation
public import SFLean.W.LNX038.Invariance
public import SFLean.W.LNX041.Exposure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Factor
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

/-- The actual probability of a full ordered-list allocation. -/
def allocationWeight (p : Parameters) (s : SlabSample p) (L : Allocation p) : ℝ≥0∞ :=
  ∏ v, if L v ∈ listChoices p s v then ((listChoices p s v).card : ℝ≥0∞)⁻¹ else 0

theorem listLaw_singleton (p : Parameters) (s : SlabSample p) (v : ActiveCell p)
    (L : LabelList p) :
    listLaw p s v {L} =
      if L ∈ listChoices p s v then ((listChoices p s v).card : ℝ≥0∞)⁻¹ else 0 := by
  simp [listLaw, Measure.finsetSum_apply, Measure.dirac_apply', Set.indicator_apply]

theorem allocationLaw_singleton (p : Parameters) (s : SlabSample p) (L : Allocation p) :
    allocationLaw p s {L} = allocationWeight p s L := by
  letI := SFLean.Full.W.LNX034.listLaw_probability p s
  rw [allocationLaw, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun v _ => listLaw_singleton p s v (L v)

theorem measurable_allocationWeight (p : Parameters) (L : Allocation p) :
    Measurable (fun s => allocationWeight p s L) := by
  simp_rw [← allocationLaw_singleton]
  exact (Measure.measurable_coe (measurableSet_singleton L)).comp
    (SFLean.Full.W.LNX034.allocationLaw_measurable p)

/-- Countable summation retains the exact list probabilities. -/
theorem lintegral_allocationLaw (p : Parameters) (s : SlabSample p)
    (f : Allocation p → ℝ≥0∞) :
    (∫⁻ L, f L ∂allocationLaw p s) = ∑' L, f L * allocationWeight p s L := by
  letI := SFLean.Full.W.LNX041.labelList_countable p
  rw [lintegral_countable']
  simp_rw [allocationLaw_singleton]

/-- The scalar probability of every allocation is constant on a permitted fiber. -/
theorem allocationWeight_reconstruct (p : Parameters) (z : Marked p) (hz : selected p z)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p (expose p z) π)
    (ω : Row p → Path)
    (hret : ∀ i ∈ rows p (expose p z), ω i ∈ permitted p (expose p z) i (π i))
    (hfr : ∀ i ∉ rows p (expose p z), ω i = frozenPath p (expose p z) i)
    (L : Allocation p) :
    allocationWeight p (reconstruct p (expose p z) π ω).1 L =
      allocationWeight p z.1 L := by
  rw [← allocationLaw_singleton, ← allocationLaw_singleton,
    SFLean.Full.W.LNX038.allocationLaw_invariance p z hz π hπ ω hret hfr]

end SFLean.Full.W.CC01.Factor
