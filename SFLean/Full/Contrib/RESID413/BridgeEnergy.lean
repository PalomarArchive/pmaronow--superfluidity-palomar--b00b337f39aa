module

public import SFLean.Full.Contrib.RESID4.Native
public import SFLean.Full.Contrib.RESID301.Energy
public import SFLean.W.RESID320.Spectral

@[expose] public section

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.RESID413
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID321 SFLean.Full.Contrib.RESID301
open SFLean.Full.W.RESID320 SFLean.Full.W.THW007

/-- The native kinetic energy family has the literal bridge row as its
pointwise representative on its closed scalar carrier. This has no spectral
or weak-eigenvector input. -/
def LocalBridgeEnergyRepresentationStatement : Prop :=
  ∀ g, geometryValid g → ∀ O : Set Point, IsOpen O →
    pointLaw g (physicalRegion g ∩ O) ≠ ⊤ →
    ∃ (P : ℝ → SFLean.Full.Operators.physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)) →L[ℂ]
        SFLean.Full.Operators.physicalSpace (localHilbertForm g O : Set (HilbertJet g 1))) (M : ℝ),
      FormEnergyFamily (H := Scalar g 1) (ι := Direction 1) (localHilbertForm g O : Set (HilbertJet g 1))
        (fun u => kinetic (jetEquiv g 1 u)) P M ∧
      ∀ s : SFLean.Full.Defs.Paths.Duration,
        ∀ f : SFLean.Full.Operators.physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)),
          ∀ᵐ X ∂configLaw g 1,
            ∀ hr : MemLp (nativeHalfRow g O s X) 2 (configLaw g 1),
              inner ℂ (hr.toLp (nativeHalfRow g O s X)) (f : Scalar g 1) =
                ((P (s.val / 2) f : SFLean.Full.Operators.physicalSpace
                  (localHilbertForm g O : Set (HilbertJet g 1))) : Scalar g 1) X

end SFLean.Full.Contrib.RESID413
