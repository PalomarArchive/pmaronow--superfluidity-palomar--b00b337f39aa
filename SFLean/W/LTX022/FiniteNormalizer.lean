module

public import SFLean.Full.Torus.Exposure
public import SFLean.W.SLW042.PhysicalBridges
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SFLean.Full.W.LTX022

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem singleBridge_finite (p : SlabParams) (E : Exposed p) (i j : Row p) :
    IsFiniteMeasure (singleBridge p E i j) := by
  have := SFLean.Full.W.SLW042.torusBridge_finite 1 (side p) (slabDuration p)
    (fun _ => representative p.N (side p) E.1.1 i)
    (fun _ => representative p.N (side p) E.1.2 j)
  unfold singleBridge
  infer_instance

theorem rowKernel_finite (p : SlabParams) (E : Exposed p) (i j : Row p) :
    IsFiniteMeasure (rowKernel p E i j) := by
  have := singleBridge_finite p E i j
  unfold rowKernel
  infer_instance

theorem referenceRow_finite (p : SlabParams) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (i : Row p) :
    IsFiniteMeasure (referenceRow p E π i) := by
  unfold referenceRow
  split
  · exact rowKernel_finite p E i (π i)
  · infer_instance

theorem matchingMeasure_finite (p : SlabParams) (E : Exposed p)
    (π : Equiv.Perm (Row p)) : IsFiniteMeasure (matchingMeasure p E π) := by
  have := fun i => referenceRow_finite p E π i
  unfold matchingMeasure
  split <;> infer_instance

theorem matchingRaw_finite (p : SlabParams) (E : Exposed p) :
    IsFiniteMeasure (matchingRaw p E) := by
  have := fun π => matchingMeasure_finite p E π
  unfold matchingRaw
  infer_instance

theorem Xi_lt_top (p : SlabParams) (E : Exposed p) : Xi p E < ⊤ := by
  have := matchingRaw_finite p E
  exact measure_lt_top (matchingRaw p E) univ

theorem FiniteNormalizerStatement_holds : SFLean.Full.Torus.FiniteNormalizerStatement := by
  intro p _ E _
  exact Xi_lt_top p E

end SFLean.Full.W.LTX022
