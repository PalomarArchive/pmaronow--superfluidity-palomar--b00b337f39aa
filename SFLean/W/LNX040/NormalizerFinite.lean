module

public import SFLean.Full.NCRI.LocalNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.LNX040
open SFLean.Full.NCRI
open SFLean.Full.NCRI.Local

theorem bridgeLaw_finite (δ : Duration) (y z : R3) :
    IsFiniteMeasure (bridgeLaw δ y z) := by
  let : IsProbabilityMeasure SFLean.Full.Defs.Paths.noiseLaw := by
    unfold SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  unfold bridgeLaw SFLean.Full.Defs.Paths.singleBridge
    SFLean.Full.Defs.Paths.normalizedEuclideanBridge SFLean.Full.Defs.Paths.independentNoise
  infer_instance

theorem bridgeMeasure_finite (δ : Duration) (y z : R3) :
    IsFiniteMeasure (bridgeMeasure δ y z) := by
  let := bridgeLaw_finite δ y z
  exact (bridgeLaw δ y z).smul_finite ENNReal.ofReal_ne_top

theorem rowKernel_finite (p : Parameters) (E : Exposed p) (i j : Row p) :
    IsFiniteMeasure (rowKernel p E i j) := by
  let := bridgeMeasure_finite (delta p) (E.1.1 i) (E.1.2 j)
  unfold rowKernel
  infer_instance

theorem referenceRow_finite (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (i : Row p) :
    IsFiniteMeasure (referenceRow p E π i) := by
  unfold referenceRow
  split_ifs
  · exact rowKernel_finite p E i (π i)
  · infer_instance

theorem matchingMeasure_finite (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) : IsFiniteMeasure (matchingMeasure p E π) := by
  let := referenceRow_finite p E π
  unfold matchingMeasure
  split_ifs <;> infer_instance

theorem matchingRaw_finite (p : Parameters) (E : Exposed p) :
    IsFiniteMeasure (matchingRaw p E) := by
  let := matchingMeasure_finite p E
  unfold matchingRaw
  infer_instance

theorem Xi_lt_top (p : Parameters) (E : Exposed p) : Xi p E < ⊤ := by
  let := matchingRaw_finite p E
  exact measure_lt_top (matchingRaw p E) univ

theorem NormalizerFiniteStatement_holds :
    SFLean.Full.NCRI.Local.NormalizerFiniteStatement := by
  intro p _ E _
  exact Xi_lt_top p E

end SFLean.Full.W.LNX040
