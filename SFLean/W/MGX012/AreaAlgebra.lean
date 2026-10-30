module

public import SFLean.Full.Magnetic.AreaInputs
public import SFLean.W.PATH006.AreaGeometry

@[expose] public section

noncomputable section
open Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.MGX012
open SFLean.Full.Defs.Paths

/-- Reference-point change for a path whose sums converge at center zero. -/
theorem singleArea_reference_of_zero (a b : R3) (x : C(Time, R3))
    (hx : ∃ v, Tendsto (fun m => singleLeftSum m 0 x) atTop (𝓝 v)) :
    singleArea b x = singleArea a x +
      (1/2 : ℝ) • cross3 (a-b) (x oneTime-x zeroTime) := by
  rw [SFLean.Full.W.PATH006.singleArea_origin 0 b x hx,
    SFLean.Full.W.PATH006.singleArea_origin 0 a x hx,
    sub_zero, sub_zero, SFLean.Full.W.PATH006.cross3_sub_left, smul_sub]
  abel

theorem N1AlgebraStatement_holds : SFLean.Full.Magnetic.N1AlgebraStatement := by
  intro N x a b hx
  unfold SFLean.Full.Magnetic.euclideanArea
  simp_rw [singleArea_reference_of_zero a b _ (hx _)]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum]
  congr 1
  congr 1
  change (∑ i, SFLean.Full.W.PATH006.crossLeft (a-b)
      (x oneTime i-x zeroTime i)) =
    SFLean.Full.W.PATH006.crossLeft (a-b) (∑ i, (x oneTime i-x zeroTime i))
  rw [← map_sum]

end SFLean.Full.W.MGX012
