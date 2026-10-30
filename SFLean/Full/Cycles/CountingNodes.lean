module

public import SFLean.Full.Cycles.Measurability

@[expose] public section

/-! Marked cycles are counted with their support and complement permutation. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Cycles
open SFLean.Full.Defs.Paths

def SingleCycle {N : ℕ} (S : Finset (Fin N)) :=
  {ρ : Equiv.Perm S // ∀ i j, ρ.SameCycle i j}
def SupportedData (N m : ℕ) :=
  Σ S : {S : Finset (Fin N) // S.card = m},
    SingleCycle S.val × Equiv.Perm (Fin (N - m))

def SupportedCycleCodeStatement : Prop :=
  ∀ (N : ℕ) (S : Finset (Fin N)), S.Nonempty →
    Nonempty (SingleCycle S ≃ Equiv.Perm (Fin (S.card - 1)))

def MarkedSupportEquivalenceStatement : Prop :=
  OrbitEnumerationStatement → RootPartitionStatement →
  ∀ (N m : ℕ), 1 ≤ m → m ≤ N →
    ∃ e : MarkedCycle N m ≃ SupportedData N m,
      ∀ p, (e p).2.2 = remainderPermutation p

def MarkedCycleCodingStatement : Prop :=
  SupportedCycleCodeStatement → MarkedSupportEquivalenceStatement →
  OrbitEnumerationStatement → RootPartitionStatement →
  ∀ (N m : ℕ), 1 ≤ m → m ≤ N →
    ∃ e : MarkedCycle N m ≃ CycleData N m,
      ∀ p, (e p).2.2 = remainderPermutation p

/-- The weighted identity keeps the complement permutation, not just cardinalities. -/
def MarkedWeightSumStatement : Prop :=
  SupportedCycleCodeStatement → MarkedSupportEquivalenceStatement →
  OrbitEnumerationStatement → RootPartitionStatement → MarkedCycleCodingStatement →
  ∀ (N : ℕ) (R : ∀ m : ℕ, Equiv.Perm (Fin (N - m)) → ℝ≥0∞),
    (∑ π : Equiv.Perm (Fin N), ∑ i ∈ roots π,
      R (cycleLength π i) (complementPermutation π i)) =
    ∑ m ∈ Finset.Icc 1 N,
      (N.choose m * (m - 1).factorial : ℕ) * ∑ ρ : Equiv.Perm (Fin (N - m)), R m ρ

def FactorialCoefficientStatement : Prop :=
  ∀ (N m : ℕ), 1 ≤ m → m ≤ N →
    (N.factorial : ℝ≥0∞)⁻¹ * (N.choose m * (m - 1).factorial : ℕ) *
      ((N - m).factorial : ℝ≥0∞) = (m : ℝ≥0∞)⁻¹

end SFLean.Full.Cycles
