module

public import SFLean.Full.Contrib.FRONT08S.SmoothAction

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.FRONT202O
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007 SFLean.Full.W.RESID320 SFLean.Full.W.RESID413S
open SFLean.Full.W.FRONT08S

/-- The torus clause of `FRONT08S.SmoothCoreBridgeActionStatement`, with every
original guard. The container clause is proved unconditionally in
`SFLean.W.FRONT202O.ContainerAction`. -/
def TorusSmoothCoreBridgeActionStatement : Prop :=
  ∀ L : OAI.HardSphere.Length, geometryValid (.torus L) →
    ∀ O : Set Point, IsOpen O →
    pointLaw (.torus L) (physicalRegion (.torus L) ∩ O) ≠ ⊤ →
    ∀ s : SFLean.Full.Defs.Paths.Duration,
      ∀ f : SFLean.Full.Operators.physicalSpace
        (localHilbertForm (.torus L) O : Set (HilbertJet (.torus L) 1)),
      (f : Scalar (.torus L) 1) ∈ localScalarCore (.torus L) O →
        ∀ᵐ X ∂configLaw (.torus L) 1,
          X 0 ∈ RESID321.nativeRegion (.torus L) O →
          ∀ hr : MemLp (RESID321.nativeHalfRow (.torus L) O s X) 2 (configLaw (.torus L) 1),
            inner ℂ (hr.toLp (RESID321.nativeHalfRow (.torus L) O s X))
                (f : Scalar (.torus L) 1) =
              (localHeat (.torus L) O (s.val / 2) f : Scalar (.torus L) 1) X

end SFLean.Full.Contrib.FRONT202O
