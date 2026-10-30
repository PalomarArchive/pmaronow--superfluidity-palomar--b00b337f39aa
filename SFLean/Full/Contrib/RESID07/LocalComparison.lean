module

public import SFLean.Full.Contrib.AFD12.TraceNodes
public import SFLean.Full.Contrib.ACAL17.BridgeTrace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.RESID07
open SFLean.Full.Thermal.Energy

/-- Finite native traces on positive-volume proper torus regions are bounded
by the fixed ambient Fourier density. No comparison constant is selected. -/
def TorusFiniteFreeTraceStatement : Prop :=
  ∀ L : OAI.HardSphere.Length, geometryValid (.torus L) →
    ∀ O : Set Point, IsOpen O → O ≠ univ →
    pointLaw (.torus L) O ≠ 0 → pointLaw (.torus L) O ≠ ⊤ →
    ∀ t : SFLean.Full.Defs.Paths.Duration, ∀ n : ℕ,
      (∑ k ∈ Finset.range n, heatWeight t.val⁻¹
        (minmaxOn (formDomain (.torus L) 0 1 O true)
          (fun u => (1/3 : ℝ) * kinetic u) k)) ≤
      pointLaw (.torus L) O * ACAL17.freeDiagonal (.torus L)
        ⟨(1/3 : ℝ) * t.val, mul_pos (by norm_num) t.property⟩

/-- The container counterpart uses the concrete Euclidean Gaussian density.
Only positive-volume regions and finite spectral truncations remain. -/
def ContainerFiniteFreeTraceStatement : Prop :=
  ∀ U : Set Point, geometryValid (.container U) →
    ∀ O : Set Point, IsOpen O →
    euclideanLaw (U ∩ O) ≠ 0 → euclideanLaw (U ∩ O) ≠ ⊤ →
    ∀ t : SFLean.Full.Defs.Paths.Duration, ∀ n : ℕ,
      (∑ k ∈ Finset.range n, heatWeight t.val⁻¹
        (minmaxOn (formDomain (.container U) 0 1 O true)
          (fun u => (1/3 : ℝ) * kinetic u) k)) ≤
      euclideanLaw (U ∩ O) * ACAL17.freeDiagonal (.container U)
        ⟨(1/3 : ℝ) * t.val, mul_pos (by norm_num) t.property⟩

end SFLean.Full.Contrib.RESID07
