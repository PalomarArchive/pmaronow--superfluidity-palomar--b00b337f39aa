module

public import SFLean.Full.Cycles.ProductNodes
public import SFLean.Full.Cycles.CountingNodes

@[expose] public section

/-! Raw expectation, deletion, and finite combinatorial assembly. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Cycles
open SFLean.Full.Defs.Paths

def PartitionRegularityStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration), Std N L a →
    partition N L a β ≠ 0 ∧ partition N L a β ≠ ⊤

def ZeroParticlePartitionStatement : Prop :=
  ∀ (L : Length) (a : ℝ) (β : Duration), partition 0 L a β = 1

def RawCycleExpansionStatement : Prop :=
  JoinContinuityStatement → DomainMeasurableStatement → EuclideanKernelMeasurableStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (F : ∀ m : ℕ, Loop L → ℝ≥0∞), (∀ m, Measurable (F m)) →
    (∫⁻ s, cycleSum N L F s ∂rawBose N L a β) =
      (N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin N),
        ∑ i ∈ roots π, markedIntegral N L a β π i (F (cycleLength π i))

def ComplementPartitionStatement : Prop :=
  DomainMeasurableStatement → EuclideanKernelMeasurableStatement →
  ∀ (r : ℕ) (L : Length) (a : ℝ) (β : Duration),
    (∑ ρ : Equiv.Perm (Fin r), survivingPermutationLaw r L a β ρ univ) =
      (r.factorial : ℝ≥0∞) * partition r L a β

def DeleteSurvivalStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (π : Equiv.Perm (Fin N)) (i : Fin N)
    (x : ConfigurationPath N L), x ∈ survives N L a →
      deletePath L π i x ∈ survives (N - cycleLength π i) L a

def MarkedDeletionStatement : Prop :=
  OrbitEnumerationStatement → CycleSplitLabelsStatement → StartProductSplitStatement →
  EuclideanProductSplitStatement → TorusPermutationProductStatement →
  EuclideanKernelMeasurableStatement → EuclideanBridgeSplitStatement → BridgeRepresentativeStatement →
  JoinContinuityStatement → CyclicBridgeConcatenationStatement → CycleProductLawStatement →
  DomainMeasurableStatement → DeleteSurvivalStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (π : Equiv.Perm (Fin N))
    (i : Fin N) (F : Loop L → ℝ≥0∞), Measurable F →
    markedIntegral N L a β π i F ≤
      (∫⁻ γ, F γ ∂loopBridge L (multipleDuration (cycleLength π i) (cycle_length_pos π i) β)) *
        survivingPermutationLaw (N - cycleLength π i) L a β (complementPermutation π i) univ

/-- Pure finite-sum arithmetic after each marked term has been bounded. -/
def RawDeletionBoundStatement : Prop :=
  SupportedCycleCodeStatement → MarkedSupportEquivalenceStatement → OrbitEnumerationStatement →
  RootPartitionStatement → MarkedCycleCodingStatement → MarkedWeightSumStatement →
  FactorialCoefficientStatement → ComplementPartitionStatement →
  DomainMeasurableStatement → EuclideanKernelMeasurableStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (F : ∀ m : ℕ, Loop L → ℝ≥0∞),
    (∀ π : Equiv.Perm (Fin N), ∀ i ∈ roots π,
      markedIntegral N L a β π i (F (cycleLength π i)) ≤
        (∫⁻ γ, F (cycleLength π i) γ
          ∂loopBridge L (multipleDuration (cycleLength π i) (cycle_length_pos π i) β)) *
          survivingPermutationLaw (N - cycleLength π i) L a β (complementPermutation π i) univ) →
    (N.factorial : ℝ≥0∞)⁻¹ *
      (∑ π : Equiv.Perm (Fin N), ∑ i ∈ roots π,
        markedIntegral N L a β π i (F (cycleLength π i))) ≤
      ∑ m ∈ Finset.Icc 1 N, ((m : ℝ≥0∞)⁻¹ * partition (N - m) L a β) *
        ∫⁻ γ, F m γ ∂(if hm : 0 < m then loopBridge L (multipleDuration m hm β) else 0)

end SFLean.Full.Cycles
