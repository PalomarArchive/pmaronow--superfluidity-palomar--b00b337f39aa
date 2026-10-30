module

public import SFLean.Full.Response.PathTraceNodes
public import SFLean.W.PATH028.Haar

@[expose] public section

/-! Agreement of the operator and path configuration laws. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace SFLean.Full.W.WRX021

open SFLean.Full.Operators

theorem circleLaw_eq_circleLebesgue (L : Length) :
    circleLaw L = SFLean.Full.W.PATH028.circleLebesgue L := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  simpa only [circleLaw, realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume,
    restrict_Ico_eq_restrict_Ioc, zero_add, SFLean.Full.W.PATH028.circleLebesgue] using
    (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem NamedTorusLawAgreementStatement_holds :
    SFLean.Full.Response.NamedTorusLawAgreementStatement := by
  intro N L
  rw [torusLaw, SFLean.Full.W.PATH028.torusLebesgue_eq_pi]
  simp only [circleLaw_eq_circleLebesgue]

end SFLean.Full.W.WRX021
