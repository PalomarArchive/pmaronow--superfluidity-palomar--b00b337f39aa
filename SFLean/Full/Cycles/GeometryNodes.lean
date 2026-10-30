module

public import SFLean.Full.Cycles.Vocabulary
public import SFLean.Full.Defs.Paths.BridgeNodes

@[expose] public section

/-! Geometry and finite-orbit leaves. Analytic inputs remain explicit propositions. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Cycles
open SFLean.Full.Defs.Paths

def OrbitEnumerationStatement : Prop :=
  ∀ (N : ℕ) (π : Equiv.Perm (Fin N)) (i : Fin N),
    Function.Injective (cycleLabels π i) ∧
    (∀ j, j ∈ orbit π i ↔ ∃ k, cycleLabels π i k = j) ∧
    (π ^ cycleLength π i) i = i

def RootPartitionStatement : Prop :=
  ∀ (N : ℕ) (π : Equiv.Perm (Fin N)) (j : Fin N),
    ∃! i, i ∈ roots π ∧ j ∈ orbit π i

def JoinContinuityStatement : Prop :=
  ∀ (m : ℕ) (L : Length) (x : ConfigurationPath m L),
    cyclicEndpoints m L x → Continuous (joinEval m L x)

def JoinEndpointsStatement : Prop :=
  JoinContinuityStatement →
  ∀ (m : ℕ) (hm : 0 < m) (L : Length) (x : ConfigurationPath m L),
    cyclicEndpoints m L x →
      joinLoop m L x zeroTime = x zeroTime ⟨0, hm⟩ ∧
      joinLoop m L x oneTime = x zeroTime ⟨0, hm⟩

def CycleEndpointsStatement : Prop :=
  OrbitEnumerationStatement →
  ∀ (N : ℕ) (L : Length) (s : Sample N L), closedEndpoints N L s →
    ∀ i, cyclicEndpoints (cycleLength (permutation s.1) i) L
      (cyclePath L (permutation s.1) i s.2)

def JoinDisplacementStatement : Prop :=
  JoinContinuityStatement → LiftExistsStatement → LiftDisplacementUniqueStatement →
  ∀ (m : ℕ) (L : Length) (x : ConfigurationPath m L), cyclicEndpoints m L x →
    displacement L (joinLoop m L x) = ∑ i, displacement L (particlePath m L x i)

def ClosedLoopIntegerStatement : Prop :=
  LiftExistsStatement →
  ∀ (L : Length) (γ : Loop L), γ oneTime = γ zeroTime →
    ∃ k : Z3, loopWinding L γ = integerVector k

def BoseEndpointsStatement : Prop :=
  EuclideanEndpointStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration),
    ∀ᵐ s ∂bose N L a β, closedEndpoints N L s

def CycleDisplacementStatement : Prop :=
  OrbitEnumerationStatement → RootPartitionStatement → CycleEndpointsStatement →
  JoinContinuityStatement → JoinDisplacementStatement →
  LiftExistsStatement → LiftDisplacementUniqueStatement →
  ∀ (N : ℕ) (L : Length) (s : Sample N L), closedEndpoints N L s →
    winding N L s = ((cycles N L s).map (fun c => loopWinding L c.2)).sum

def CycleIntegerStatement : Prop :=
  OrbitEnumerationStatement → CycleEndpointsStatement → JoinContinuityStatement →
  JoinEndpointsStatement → ClosedLoopIntegerStatement → LiftExistsStatement →
  ∀ (N : ℕ) (L : Length) (s : Sample N L), closedEndpoints N L s →
    ∀ c ∈ cycles N L s, loopWinding L c.2 = integerVector (integerLoopWinding L c.2)

end SFLean.Full.Cycles
