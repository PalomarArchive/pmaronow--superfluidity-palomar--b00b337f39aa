module

public import SFLean.W.LTX021.Bridges

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option maxHeartbeats 400000

namespace SFLean.Full.W.LTX021
open SFLean.Full.Torus SFLean.Full.Defs.Paths

theorem referenceRow_finite (p : SlabParams) (hs : standing p) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (i : Row p) : IsFiniteMeasure (referenceRow p E π i) := by
  unfold referenceRow
  split_ifs
  · exact rowKernel_finite p hs E i (π i)
  · infer_instance

theorem measurable_referenceRow (hb : HalfEventsBorelStatement) (p : SlabParams)
    (hs : standing p) (π : Equiv.Perm (Row p)) (i : Row p) :
    Measurable (fun E => referenceRow p E π i) := by
  have hr : MeasurableSet {E : Exposed p | i ∈ rows p E} :=
    ((Set.to_countable {R : Finset (Row p) | i ∈ R}).measurableSet).preimage (measurable_rows p)
  exact Measurable.ite hr (measurable_rowKernel hb p hs i (π i))
    (Measure.measurable_dirac.comp (measurable_frozenPath p i))

theorem referenceProduct_finite (p : SlabParams) (hs : standing p) (E : Exposed p)
    (π : Equiv.Perm (Row p)) : IsFiniteMeasure (Measure.pi (referenceRow p E π)) := by
  letI : ∀ i, IsFiniteMeasure (referenceRow p E π i) := referenceRow_finite p hs E π
  infer_instance

theorem measurable_referenceProduct (hb : HalfEventsBorelStatement) (p : SlabParams)
    (hs : standing p) (π : Equiv.Perm (Row p)) :
    Measurable (fun E => Measure.pi (referenceRow p E π)) :=
  measurable_pi_finite (fun E => referenceRow p E π)
    (measurable_referenceRow hb p hs π) (fun E => referenceRow_finite p hs E π)

theorem measurable_matchingMeasure (hb : HalfEventsBorelStatement) (p : SlabParams)
    (hs : standing p) (π : Equiv.Perm (Row p)) :
    Measurable (fun E => matchingMeasure p E π) := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let B : Set (Exposed p × (Row p → RowPath p)) :=
    {z | reconstruct p z.1 π z.2 ∈ A ∧ pairCheck p z.1 z.2}
  have hB : MeasurableSet B :=
    (hA.preimage (measurable_reconstruct p π)).inter (measurableSet_pairCheck p)
  have hm := measurable_fiber_eval (fun E => Measure.pi (referenceRow p E π))
    (measurable_referenceProduct hb p hs π) (fun E => referenceProduct_finite p hs E π) hB
  have heval (E : Exposed p) :
      (((Measure.pi (referenceRow p E π)).restrict {ω | pairCheck p E ω}).map
        (reconstruct p E π)) A =
          (Measure.pi (referenceRow p E π)) (Prod.mk E ⁻¹' B) := by
    have hrec : Measurable (reconstruct p E π) :=
      (measurable_reconstruct p π).comp measurable_prodMk_left
    rw [Measure.map_apply hrec hA, Measure.restrict_apply (hA.preimage hrec)]
    rfl
  have ht : Measurable (fun E =>
      (((Measure.pi (referenceRow p E π)).restrict {ω | pairCheck p E ω}).map
        (reconstruct p E π)) A) := by
    simpa only [heval] using hm
  have h : Measurable (fun E => if matchesFrozen p E π then
      (((Measure.pi (referenceRow p E π)).restrict {ω | pairCheck p E ω}).map
        (reconstruct p E π)) A else (0 : ℝ≥0∞)) :=
    Measurable.ite (measurableSet_matchesFrozen p π) ht measurable_const
  convert h using 1
  funext E
  unfold matchingMeasure
  split_ifs <;> rfl

theorem MatchingKernelBorelStatement_holds : SFLean.Full.Torus.MatchingKernelBorelStatement := by
  intro hb _ p hs A hA
  simp only [matchingRaw, Measure.sum_apply _ hA]
  exact Measurable.ennreal_tsum fun π =>
    (Measure.measurable_coe hA).comp (measurable_matchingMeasure hb p hs π)

end SFLean.Full.W.LTX021
