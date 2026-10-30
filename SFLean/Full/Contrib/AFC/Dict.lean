module

public import SFLean.Full.Thermal.Slab.FreeSplits

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.AFC
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

def increment (a b : ℝ) (w : SinglePath) : SinglePath :=
  ⟨fun u => w (intervalTime a b u) - w (clampTime a), by
    unfold intervalTime clampTime
    fun_prop⟩

def pin (y z : R3) (w : SinglePath) : SinglePath :=
  ⟨fun a => (1-a.val) • y + a.val • z + w a -
    ((1-a.val) • w zeroTime + a.val • w oneTime), by fun_prop⟩

def halfPair (w : SinglePath) : SinglePath × SinglePath :=
  (increment 0 (1/2) w, increment (1/2) 1 w)

def twoPin (y u z : R3) (w : SinglePath) : SinglePath :=
  concatenate (pin y u (halfPair w).1) (pin u z (halfPair w).2)

/-- Scalar diameter law of a strictly positive subinterval. -/
def IntervalDiameterLawStatement : Prop :=
  ∀ u : ℝ, 0 < u → ∀ y a b, 0 ≤ a → a < b → b ≤ 1 →
    (motion u y).map (diameterOn a b) =
      (motion (u*(b-a)) 0).map pathDiameter

/-- Centering the two prescribed endpoints gives the literal normalized bridge. -/
def PinMotionLawStatement : Prop :=
  ∀ u : ℝ, 0 < u → ∀ y z,
    (motion u 0).map (pin y z) = bridge u y z

/-- The two centered half increments have the product of the native motion laws. -/
def HalfMotionLawStatement : Prop :=
  ∀ t : ℝ, 0 < t →
    (motion (2*t) 0).map halfPair = (motion t 0).prod (motion t 0)

end SFLean.Full.Contrib.AFC
