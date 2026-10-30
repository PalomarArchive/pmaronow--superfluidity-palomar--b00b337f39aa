module

public import SFLean.Full.Contrib.AFC.Dict
public import SFLean.Full.Fix2.THM2.Free

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.AFC
open SFLean.Full.Thermal.Slab

def meshCubic (q : Parameters) (j : Fin (meshCount q)) (z : SinglePath) : ℝ :=
  (1+meshOscillation q j z)^3
def meshCentered (q : Parameters) (y : SFLean.Full.Defs.Paths.R3)
    (j : Fin (meshCount q)) (z : SinglePath) : ℝ :=
  meshCubic q j z - ∫ w, meshCubic q j w ∂motion (delta q) y
def meshWord (q : Parameters) (y : SFLean.Full.Defs.Paths.R3) {k : ℕ}
    (f : Fin (2*k) → Fin (meshCount q)) (z : SinglePath) : ℝ :=
  ∏ a, meshCentered q y (f a) z
def repeatedWords (q : Parameters) (k : ℕ) :
    Finset (Fin (2*k) → Fin (meshCount q)) := by
  classical
  exact Finset.univ.filter fun f =>
    ∀ j, (Finset.univ.filter fun a => f a = j).card ≠ 1

/-- All powers on the fixed, nonzero native Brownian law. -/
def MotionPowerStatement : Prop :=
  ∀ p : ℕ, Integrable (fun z => (1+pathDiameter z)^p) (motion 2 0)

/-- This reuses the native independence contract without changing its observable. -/
def MeshIndependenceLeafStatement : Prop :=
  ∀ q : Parameters, 0 < q.t → MeshIndependenceStatement q

def MeshMeanFromIntervalsStatement : Prop :=
  IntervalDiameterLawStatement →
    ∀ s : Spatial, SFLean.Full.Fix2.THM2.MeshMeanBoundStatementV2 s

def MeshPowerStatement : Prop :=
  ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Spatial) (q : Parameters), scaleRanges s q →
    ∀ y (j : Fin (meshCount q)),
      Integrable (fun z => |meshCubic q j z|^p) (motion (delta q) y) ∧
      (∫ z, |meshCubic q j z|^p ∂motion (delta q) y) ≤ C

def MeshPowerFromIntervalsStatement : Prop :=
  IntervalDiameterLawStatement → MotionPowerStatement → MeshPowerStatement

/-- A single centered product: integrability, a uniform bound, and singleton cancellation. -/
def CenteredWordStatement : Prop :=
  MeshIndependenceLeafStatement → MeshPowerStatement →
    ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Spatial) (q : Parameters), scaleRanges s q → ∀ y
      (f : Fin (2*k) → Fin (meshCount q)),
      Integrable (meshWord q y f) (motion (delta q) y) ∧
      |∫ z, meshWord q y f z ∂motion (delta q) y| ≤ C ∧
      ((∃ j, (Finset.univ.filter fun a => f a = j).card = 1) →
        (∫ z, meshWord q y f z ∂motion (delta q) y) = 0)

/-- Count words without a singleton; at most k distinct mesh labels occur. -/
def RepeatedWordCountStatement : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 < C ∧
    ∀ q : Parameters, 0 < halfMesh q →
      ((repeatedWords q k).card : ℝ) ≤ C*(halfMesh q : ℝ)^k

end SFLean.Full.Contrib.AFC
