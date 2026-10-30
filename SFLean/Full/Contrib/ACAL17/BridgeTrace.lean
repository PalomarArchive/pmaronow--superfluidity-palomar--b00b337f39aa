module

public import SFLean.Full.Thermal.Energy.EntropyInterface
public import SFLean.Full.Normal.TraceNodes
public import SFLean.Full.Defs.Paths.Gaussian

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.ACAL17
open SFLean.Full.Thermal.Energy

/-- The literal one-particle Euclidean bridge, with survival at every time. -/
def killedPointMass (R : Set Point) (s : SFLean.Full.Defs.Paths.Duration)
    (x y : Point) : ℝ≥0∞ :=
  SFLean.Full.Defs.Paths.euclideanBridge 1 s
    (fun _ => WithLp.toLp 2 x) (fun _ => WithLp.toLp 2 y)
    {p | ∀ u, (fun c => p u 0 c) ∈ R}

/-- The torus keeps every lifted endpoint. The container keeps its physical region. -/
def killedDiagonal (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (x : Point) : ℝ≥0∞ :=
  match g with
  | .torus L => ∑' k : Fin 3 → ℤ,
      killedPointMass O s x (fun c => x c + L.val * (k c : ℝ))
  | .container U => killedPointMass (U ∩ O) s x x

def killedDiagonalTrace (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) : ℝ≥0∞ :=
  ∫⁻ x in physicalRegion g ∩ O, killedDiagonal g O s x ∂pointLaw g

/-- Free diagonal density with the unnormalized native spatial law. -/
def freeDiagonal (g : Geometry) (s : SFLean.Full.Defs.Paths.Duration) : ℝ≥0∞ :=
  match g with
  | .torus L => ENNReal.ofReal ((L.val ^ 3)⁻¹) * SFLean.Full.Normal.freeHeat L s.val
  | .container _ => ENNReal.ofReal (Real.rpow (4 * Real.pi * s.val) (-3 / 2 : ℝ))

/-- Open spectral-to-path task: finite native minmax traces are dominated by the
diagonal mass of the concrete surviving bridges. There is no Gaussian estimate
or unspecified comparison constant in this statement. -/
def OneParticleFiniteBridgeTraceStatement : Prop :=
  ∀ a : ℝ, ∀ ha : 0 < a, ∀ g, geometryValid g → ∀ O : Set Point, IsOpen O →
    pointLaw g (physicalRegion g ∩ O) ≠ ⊤ →
    ∀ t : SFLean.Full.Defs.Paths.Duration, ∀ n : ℕ,
      (∑ k ∈ Finset.range n, heatWeight t.val⁻¹
        (minmaxOn (formDomain g 0 1 O true) (fun u => a * kinetic u) k)) ≤
      killedDiagonalTrace g O ⟨a * t.val, mul_pos ha t.property⟩

end SFLean.Full.Contrib.ACAL17
