module

public import SFLean.Full.ThermalLocal.Vocabulary
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! Generator-Δ trial laws, seven targets, and the numerical regularity threshold. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths

abbrev Point := Fin 3 → ℝ
abbrev Curve := C(Time, Point)
abbrev BridgeNoise := Fin 3 → C(Time, ℝ)

def euclideanPoint (x : Point) : R3 := WithLp.toLp 2 x
def euclideanCurve (f : Curve) : C(Time, R3) :=
  ⟨fun s => euclideanPoint (f s), by unfold euclideanPoint; fun_prop⟩
def projectPoint (L : Length) (x : Point) : Torus L := fun j => (x j : AddCircle L.val)
def projectCurve (L : Length) (f : Curve) : C(Time, Torus L) :=
  ⟨fun s => projectPoint L (f s), by unfold projectPoint; fun_prop⟩
def coordinateLebesgue : Measure Point :=
  Measure.pi (fun _ : Fin 3 => StieltjesFunction.id.measure)
def bridgeNoiseLaw : Measure BridgeNoise := Measure.pi (fun _ => bridgeLaw)
def pin (f : C(Time, ℝ)) : C(Time, ℝ) :=
  f - f zeroTime • (1-timeMap) - f oneTime • timeMap
def pinned (β : BridgeNoise) : BridgeNoise := fun j => pin (β j)
def leftTime (s : Time) : Time :=
  ⟨min (2*s.val) 1, le_min (mul_nonneg (by norm_num) s.property.1) zero_le_one,
    min_le_right _ _⟩
def rightTime (s : Time) : Time :=
  ⟨max (2*s.val-1) 0, le_max_right _ _, max_le (by linarith [s.property.2]) zero_le_one⟩
def legCurve (t : ℝ) (y u : Point) (β : BridgeNoise) : Curve :=
  ⟨fun s j => (1-s.val)*y j+s.val*u j+Real.sqrt (2*t)*β j s, by fun_prop⟩
def trialCurve (t : ℝ) (y z u : Point) (β : BridgeNoise × BridgeNoise) : Curve :=
  ⟨fun s => legCurve t y u (pinned β.1) (leftTime s) +
    legCurve t z u (pinned β.2) (reverse (rightTime s)) - u, by
      unfold legCurve pinned pin leftTime rightTime reverse
      fun_prop⟩
def trialLaw (t : ℝ) (y z u : Point) : Measure Curve :=
  (bridgeNoiseLaw.prod bridgeNoiseLaw).map (trialCurve t y z u)
def referenceLaw (t : ℝ) (y z : Point) : Measure Curve :=
  bridgeNoiseLaw.map (legCurve (2*t) y z)

def targetOffset (j : Fin 7) : Point :=
  ![0, Pi.single 0 1, Pi.single 0 (-1), Pi.single 1 1, Pi.single 1 (-1),
    Pi.single 2 1, Pi.single 2 (-1)] j
def targetCell (c : Point) (j : Fin 7) : Set Point :=
  {u | ∀ k, u k - (c k + targetOffset j k) ∈ Ico (-1/2:ℝ) (1/2)}
def localEndpoints {N : ℕ} (L : Length) (v : Point) (x : ConfigurationPath N L)
    (i : Fin N) (y z : Point) : Prop :=
  projectPoint L y = x zeroTime i ∧ projectPoint L z = x oneTime i ∧
  y ∈ targetCell v 0 ∧ ‖euclideanPoint (z-v)‖ ≤ 3
def trialCutoff (p : Parameters) (c : Point) : Set Curve :=
  {f | regularLift p (euclideanCurve f) ∧ ∀ s : Time, ‖euclideanPoint (f s-c)‖ ≤ 10}
def collision {N : ℕ} (L : Length) (p : Parameters) (x : ConfigurationPath N L)
    (i : Fin N) : Set Curve :=
  {f | ∃ s : Time, torusDistance L (projectPoint L (f s)) (x s i) ≤ radius p}
def success {N : ℕ} (L : Length) (p : Parameters) (c : Point)
    (x : ConfigurationPath N L) (i : Fin N) : Set Curve :=
  {f | f ∈ trialCutoff p c ∧ ∀ j, j ≠ i → f ∉ collision L p x j}
def strong {N : ℕ} (L : Length) (p : Parameters) (c y z : Point)
    (x : ConfigurationPath N L) (i : Fin N) : Prop :=
  ∀ j : Fin 7, ENNReal.ofReal (99/100:ℝ) ≤ (coordinateLebesgue.restrict (targetCell c j))
    {u | ENNReal.ofReal (9/10:ℝ) ≤ trialLaw p.t y z u (success L p c x i)}
def useful {N : ℕ} (L : Length) (p : Parameters) (c : Point)
    (x : ConfigurationPath N L) (i : Fin N) : Prop :=
  ∃ y z : Point, localEndpoints L c x i y z ∧ strong L p c y z x i
def usefulLabels {N K : ℕ} (L : Length) (p : Parameters) (v : Fin 3 → Fin K)
    (c : Point) (x : ConfigurationPath N L) : Finset (Fin N) := by
  classical
  exact (eligibleLabels L p v x).filter (useful L p c x)

def wienerSize (ω : Direction 1 → Noise) : ℝ := ∑ j : Fin 3, ‖wienerPath (ω (0,j))‖
def cubicWienerMean : ℝ :=
  ∫ ω, (1 + 12 * wienerSize ω)^3 ∂independentNoise 1
def meanCost : ℝ := (Real.exp 1 - 1) * cubicWienerMean
/-- A fixed numerical expression, independent of all gas and spatial parameters. -/
def regularityThreshold : ℝ := 64 * (meanCost + 1)
def SpatialConstants (α₀ ell theta b Creg : ℝ) : Prop :=
  2 ≤ α₀ ∧ 0 < ell ∧ ell ≤ 1 ∧ 0 < theta ∧ 3*theta < ell/2 ∧
  0 < b ∧ b < 1 ∧ regularityThreshold ≤ Creg

end SFLean.Full.ThermalLocal
