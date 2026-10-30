module

public import SFLean.W.CC01.OldLabel.Trace
public import SFLean.W.CC01.OldLabel.Coefficients

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.OldLabel
open SFLean.Full.Contrib.CC01.OldLabel

theorem OldLabelRowCoefficientStatement_holds : OldLabelRowCoefficientStatement := by
  intro n L a β ha hne j
  filter_upwards [oldKernelRow_eigen_coefficient n L a
    (SFLean.Full.Defs.Paths.halfDuration β) ha hne j] with X hX
  rw [hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem BoseRowCoefficientStatement_holds : BoseRowCoefficientStatement := by
  intro N hN L a β ha hne j
  filter_upwards [boseKernelRow_eigen_coefficient N hN L a
    (SFLean.Full.Defs.Paths.halfDuration β) ha hne j] with X hX
  rw [hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

end SFLean.Full.W.CC01.OldLabel

namespace SFLean.Full.W.CC01

theorem DistinguishedPermutationTraceStatement_holds :
    SFLean.Full.Normal.DistinguishedPermutationTraceStatement :=
  OldLabel.distinguishedPermutationTrace_of_coefficients
    OldLabel.OldLabelRowCoefficientStatement_holds

theorem BosePermutationTraceStatement_holds :
    SFLean.Full.Normal.BosePermutationTraceStatement :=
  OldLabel.bosePermutationTrace_of_coefficients OldLabel.BoseRowCoefficientStatement_holds

theorem PartialBoseTraceComparisonStatement_holds :
    SFLean.Full.Normal.PartialBoseTraceComparisonStatement :=
  OldLabel.partialBoseTraceComparison_of_permutationTraces
    BosePermutationTraceStatement_holds DistinguishedPermutationTraceStatement_holds

end SFLean.Full.W.CC01
