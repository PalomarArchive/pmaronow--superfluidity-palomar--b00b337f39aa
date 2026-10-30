module

public import SFLean.Full.Contrib.SUPT.Residuals
public import SFLean.Full.Challenge.V2.CorrespondenceSCStiffnessPaths

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.ASLB
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Defs.Paths

/-- The frozen bridge evaluated at canonical representatives. -/
def bridgeMeasure (N : ℕ) (L : Length) (u : Duration)
    (X Y : Configuration N L) : Measure (ConfigurationPath N L) :=
  torusBridge N L u (Paths.representative N L X) (Paths.representative N L Y)

def survivingBridge (N : ℕ) (L : Length) (a : ℝ) (u : Duration)
    (X Y : Configuration N L) : Measure (ConfigurationPath N L) :=
  (bridgeMeasure N L u X Y).restrict (survives N L a)

/-- Unnormalized segment with an independent complementary duration. -/
def rawSegment (N : ℕ) (L : Length) (a : ℝ) (u v : Duration) :
    Measure (ConfigurationPath N L) :=
  (torusLebesgue N L).bind fun X =>
    (torusLebesgue N L).bind fun Y =>
      symmetrizedKernel N L a v Y X • survivingBridge N L a u X Y

def sumTime (u v : Duration) : Duration := ⟨u.val + v.val, add_pos u.property v.property⟩

def diagonalMeasure (N : ℕ) (L : Length) (a : ℝ) (u : Duration) :
    Measure (Configuration N L) :=
  (torusLebesgue N L).withDensity fun X => symmetrizedKernel N L a u X X

/-- Initial configuration of the literal unnormalized Bose loop law. -/
def LoopEndpointStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (u : Duration),
    (rawBose N L a u).map (fun x => x.2 zeroTime) = diagonalMeasure N L a u

/-- No change of path carrier is hidden in the segment notation. -/
def SlabDictionaryStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β t : Duration) (h : 2*t.val < β.val),
    torusSlab N L a β t h =
      (Paths.partition N L a β)⁻¹ • rawSegment N L a (twice t) (remainderTime β t h)

end SFLean.Full.Contrib.ASLB
