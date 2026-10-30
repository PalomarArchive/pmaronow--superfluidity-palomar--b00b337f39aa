module

public import SFLean.W.RESID413S.Semigroup
public import SFLean.Full.Contrib.RESID4.Native

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.RESID413S
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007 SFLean.Full.W.RESID320 SFLean.Full.W.RESID413S

/-- The literal native bridge has the bilinear pairings of the fixed kinetic
heat family. The input is any vector in the closed scalar carrier; the test
is any ambient L2 vector. No spectral input occurs. -/
def NativeBridgeHeatPairingStatement : Prop :=
  ∀ g, geometryValid g → ∀ O : Set Point, IsOpen O →
    pointLaw g (physicalRegion g ∩ O) ≠ ⊤ →
    ∀ s : SFLean.Full.Defs.Paths.Duration,
      ∀ f : SFLean.Full.Operators.physicalSpace
        (localHilbertForm g O : Set (HilbertJet g 1)),
      ∀ u : Scalar g 1,
        Integrable (BHYP.kernelPair (configLaw g 1)
          (RESID321.nativeHalfRow g O s) (f : Scalar g 1) u)
          ((configLaw g 1).prod (configLaw g 1)) ∧
        (∫ Z, BHYP.kernelPair (configLaw g 1)
          (RESID321.nativeHalfRow g O s) (f : Scalar g 1) u Z
          ∂((configLaw g 1).prod (configLaw g 1))) =
            inner ℂ u (localHeat g O (s.val / 2) f : Scalar g 1)

end SFLean.Full.Contrib.RESID413S
