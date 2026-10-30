module

public import SFLean.Full.Normal.Adapter
public import SFLean.Statements.Normal.Ch01

@[expose] public section

/-! Concrete Chapter 4 and Theorem 1.5 targets, independent of the solution and analytic node modules. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Normal
open SFLean.Full.Defs.Paths

def InsertionRatioStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a β : ℝ), 0 < a → 0 < β → exclusion n L a < 1 →
    (Operators.torusAllowed n L a).Nonempty →
    (Operators.torusAllowed (n + 1) L a).Nonempty ∧
      canonicalZ n L a β ≤
        ((n + 1 : ℕ) * SFLean.Normal.lam β ^ 3 /
          (L.val ^ 3 * (1 - exclusion n L a))) *
          Real.exp (β * gradientCost n L a) * canonicalZ (n + 1) L a β

def PhysicalVariance (N : ℕ) (L : Length) (a T : ℝ) : ℝ :=
  ProbabilityTheory.variance (fun s => winding N L s 0) (bose N L a (durationOfReal T⁻¹))

def PhysicalProbability (N : ℕ) (L : Length) (a T : ℝ) : ℝ :=
  (bose N L a (durationOfReal T⁻¹)).real {s | winding N L s ≠ 0}

def PhysicalMemLp (N : ℕ) (L : Length) (a T : ℝ) : Prop :=
  MemLp (fun s => winding N L s 0) 2 (bose N L a (durationOfReal T⁻¹))

def PhysicalNormalBounds (ε a ρ : ℝ) (N : ℕ → ℕ) (L : ℕ → Length) : Prop :=
  ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ k, L₀ ≤ (L k).val → ∀ T, SFLean.Normal.tHi ε ρ ≤ T →
    (allowed (N k) (L k) a).Nonempty ∧ PhysicalMemLp (N k) (L k) a T ∧
    response (N k) (L k).val a T ≤ SFLean.Normal.normalFsBound ε (L k).val T ∧
    PhysicalProbability (N k) (L k) a T ≤ SFLean.Normal.normalProbBound ε (L k).val T

def PhysicalNormalUniform (ε a ρ : ℝ) (N : ℕ → ℕ) (L : ℕ → Length) : Prop :=
  TendstoUniformlyOn (fun k T => response (N k) (L k).val a T) (fun _ => 0)
      atTop (Ici (SFLean.Normal.tHi ε ρ)) ∧
  TendstoUniformlyOn (fun k T => PhysicalVariance (N k) (L k) a T) (fun _ => 0)
      atTop (Ici (SFLean.Normal.tHi ε ρ))

/-- Theorem 1.5, P:597–604, with both limits uniform on the stated temperature interval. -/
def ThmMainNormalStatement : Prop :=
  ∀ ε a ρ N L, SFLean.Normal.NormalRegime ε a ρ N (fun k => (L k).val) →
    PhysicalNormalBounds ε a ρ N L ∧ PhysicalNormalUniform ε a ρ N L

end SFLean.Full.Normal
