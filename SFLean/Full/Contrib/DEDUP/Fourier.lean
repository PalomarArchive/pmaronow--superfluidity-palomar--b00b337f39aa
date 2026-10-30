module

public import SFLean.Full.Contrib.DEDUP.Insertion

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.DEDUP
open SFLean.Full.Thermal.Energy

def FourierBox (g : Geometry) (l : ℝ) : Prop :=
  0 < l ∧ match g with
  | .torus L => l = L.val
  | .container U => ∃ c : Point, U ⊆ cube c l

def LatticeAt (l : ℝ) (modes : Finset Point) : Prop :=
  ∀ k ∈ modes, (∑ c : Fin 3, (k c)^2) ≤ 1 ∧
    ∃ n : Fin 3 → ℤ, ∀ c, k c = 2*Real.pi*(n c : ℝ)/l

/-- Count modes by the containing cube volume, including the constant mode. -/
def LowModesStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ l : ℝ, 0 < l →
    ∃ modes : Finset Point, LatticeAt l modes ∧ c*l^3 ≤ (modes.card : ℝ)

/-- The normalized multiplier defines an operator for every supplied orbital. -/
def PlaneWaveMapsStatement : Prop :=
  ∀ p : Parameters, parametersValid p → ∀ j, 1 ≤ j →
    ∀ modes : Finset Point,
    SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2 p.geometry modes →
    ∀ w, orbitalValid p.geometry w → w.bound ≤ 2/size p.geometry → w.cost ≤ 1 →
    ∃ f : FrameData p.geometry j,
      f.frequencies = modes ∧ PlaneWaveInsertionStatement p j f w

/-- The Bessel bound retains the containing-cube to physical-volume factor. -/
def PlaneWaveBoundStatement : Prop :=
  ∀ p : Parameters, parametersValid p → ∀ j, 1 ≤ j →
    ∀ l, FourierBox p.geometry l → ∀ f : FrameData p.geometry j,
    LatticeAt l f.frequencies →
    ∀ w, orbitalValid p.geometry w → w.bound ≤ 2/size p.geometry → w.cost ≤ 1 →
    PlaneWaveInsertionStatement p j f w →
      FrameBoundStatement p j f (8*l^3/size p.geometry)

end SFLean.Full.Contrib.DEDUP
