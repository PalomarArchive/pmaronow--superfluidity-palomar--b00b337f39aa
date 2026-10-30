module

public import SFLean.W.FRONT08S.Core
public import SFLean.Full.Contrib.RESID321.Bridge

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.FRONT08S
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007 SFLean.Full.W.RESID320 SFLean.Full.W.RESID413S
open SFLean.Full.W.FRONT08S

/-- Inside the native region the fixed heat has the literal bridge action on
scalar components of smooth local core jets. No product integral, ambient
pairing or spectral data is required. -/
def SmoothCoreBridgeActionStatement : Prop :=
  ∀ g, geometryValid g → ∀ O : Set Point, IsOpen O →
    pointLaw g (physicalRegion g ∩ O) ≠ ⊤ →
    ∀ s : SFLean.Full.Defs.Paths.Duration,
      ∀ f : SFLean.Full.Operators.physicalSpace
        (localHilbertForm g O : Set (HilbertJet g 1)),
      (f : Scalar g 1) ∈ localScalarCore g O →
        ∀ᵐ X ∂configLaw g 1,
          X 0 ∈ RESID321.nativeRegion g O →
          ∀ hr : MemLp (RESID321.nativeHalfRow g O s X) 2 (configLaw g 1),
            inner ℂ (hr.toLp (RESID321.nativeHalfRow g O s X)) (f : Scalar g 1) =
              (localHeat g O (s.val / 2) f : Scalar g 1) X

end SFLean.Full.Contrib.FRONT08S
