module

public import SFLean.Full.Contrib.SUPC.Residuals
public import SFLean.Full.Contrib.ASLB.Leaves

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CSLB
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Defs.Paths

theorem containerKernel_eq (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (u : Duration)
    (X Y : Start N) : containerKernel N L a Ω u X Y =
      euclideanBridge N u X Y (containerSurvives N L a Ω) := rfl

def survivingBridge (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (u : Duration)
    (X Y : Start N) : Measure (ContainerPath N) :=
  (euclideanBridge N u X Y).restrict (containerSurvives N L a Ω)

/-- The same weighted two-endpoint integral for both geometries. -/
def segment {E P : Type} [MeasurableSpace E] [MeasurableSpace P]
    (μ : Measure E) (b : E → E → Measure P) (s : E → E → ℝ≥0∞) : Measure P :=
  μ.bind fun X => μ.bind fun Y => s Y X • b X Y

def rawSegment (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (u v : Duration) :
    Measure (ContainerPath N) :=
  segment (configurationLebesgue N) (survivingBridge N L a Ω u)
    (containerSymmetricKernel N L a Ω v)

def diagonalMeasure (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (u : Duration) :
    Measure (Start N) :=
  (configurationLebesgue N).withDensity fun X => containerSymmetricKernel N L a Ω u X X

def LoopEndpointStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3), IsOpen Ω → ∀ u : Duration,
    (rawContainerBose N L a Ω u).map (fun x => x.2 zeroTime) = diagonalMeasure N L a Ω u

def SlabDictionaryStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β t : Duration) (h : 2*t.val < β.val),
    containerSlab N L a Ω β t h =
      (Paths.containerPartition N L a Ω β)⁻¹ •
        rawSegment N L a Ω (twice t) (remainderTime β t h)

end SFLean.Full.Contrib.CSLB
