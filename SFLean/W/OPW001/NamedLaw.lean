module

public import SFLean.Full.Defs.Operators.OAIBridge
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace SFLean.Full.W.OPW001

theorem realLebesgue_eq : SFLean.Full.Operators.realLebesgue =
    (MeasureSpace.volume : Measure ℝ) :=
  (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume

theorem circleLaw_eq (L : SFLean.Full.Operators.Length) :
    SFLean.Full.Operators.circleLaw L =
      (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  unfold SFLean.Full.Operators.circleLaw
  rw [realLebesgue_eq, restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem OAINamedLawStatement_holds :
    SFLean.Full.Operators.OAINamedLawStatement := by
  intro N L
  unfold SFLean.Full.Operators.torusLaw
  simp only [circleLaw_eq]
  rfl

end SFLean.Full.W.OPW001
