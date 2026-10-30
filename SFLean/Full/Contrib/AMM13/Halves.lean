module

public import SFLean.Full.Contrib.AMM.KernelLeaves

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.AMM13
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

def translate (v : R3) (w : SinglePath) : SinglePath :=
  ⟨fun u => v + w u, by fun_prop⟩

def TranslationInvariant (B : Set SinglePath) : Prop :=
  ∀ v w, translate v w ∈ B ↔ w ∈ B

def leftTime : C(Time, Time) :=
  ⟨fun u => ⟨u.val/2, by constructor <;> linarith [u.property.1, u.property.2]⟩,
    by fun_prop⟩

def rightTime : C(Time, Time) :=
  ⟨fun u => ⟨1-u.val/2, by constructor <;> linarith [u.property.1, u.property.2]⟩,
    by fun_prop⟩

def left (w : SinglePath) : SinglePath := w.comp leftTime
def right (w : SinglePath) : SinglePath := w.comp rightTime

def halfOscillation (q : Parameters) (j : Fin (halfMesh q)) (w : SinglePath) : ℝ :=
  diameterOn ((j : ℝ)/halfMesh q) (((j : ℝ)+1)/halfMesh q) w / radius q

def halfMean (q : Parameters) (w : SinglePath) : ℝ :=
  (halfMesh q : ℝ)⁻¹ * ∑ j, (1+halfOscillation q j w)^3

def halfGood (s : Spatial) (q : Parameters) (w : SinglePath) : Prop :=
  (∀ j, halfOscillation q j w ≤ density q^(1/12 : ℝ)) ∧
  halfMean q w ≤ s.Creg ∧
  diameterOn 0 ((density q)⁻¹/q.t) w ≤ closeScale s q/8

def halfBad (s : Spatial) (q : Parameters) : Set SinglePath :=
  {w | ¬halfGood s q w}

/-- A uniform bound for endpoint-pinned half-path events, with every periodic lift included. -/
def HalfBridgeDominationStatement : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∀ g t y z (B : Set SinglePath),
    geometricRanges g → 0 < t → t ≤ 1 → MeasurableSet B → TranslationInvariant B →
    freeBridge g 1 (2*t) (fun _ => y) (fun _ => z)
      {w | left (particle w 0) ∈ B ∨ right (particle w 0) ∈ B} ≤
        ENNReal.ofReal (H*t^(-3/2 : ℝ)) * (motion t y B + motion t z B)

/-- Translation-invariant tests on the two outward-oriented Brownian halves are independent. -/
def MotionHalfProductStatement : Prop :=
  ∀ t y (B : Set SinglePath), 0 < t → MeasurableSet B → TranslationInvariant B →
    motion (2*t) y {w | left w ∈ B ∧ right w ∈ B} = (motion t y B)^2

end SFLean.Full.Contrib.AMM13
