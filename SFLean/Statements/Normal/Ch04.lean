module

public import SFLean.Statements.Normal.Model

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! L4 targets from Chapter 4, edaf382. The insertion estimate itself is an import. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Normal

/-- Lemma 4.1 (`lem:normal-ratio`), the printed telescoping consequence. -/
def LemNormalRatioConsequenceStatement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β → epsEx N L a < 1 → ∀ m : ℕ, m ≤ N →
    G.Z (N - m) L a β ≤ fug N L a β ^ m * G.Z N L a β

/-- Proof of Theorem 1.5 (`thm:main-normal`), domain induction using Lemma 4.1.
Reading: unlike Chapter 4's standing assumptions, this conclusion does not assume a domain. -/
def NormalDomainStatement (G : TorusGas) : Prop :=
  ∀ N L a β, 0 < L → 0 < a → 0 < β → epsEx N L a < 1 → G.adm N L a

/-- Lemma 4.4 (`lem:normal-response`), variance and equivalent response estimate, as printed.
Reading: L² membership explicitly records finiteness of the variance. -/
def LemNormalResponseStatement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β → MemLp (W1 G N L a β) 2 (G.μ N L a β) ∧
    variance (W1 G N L a β) (G.μ N L a β) ≤
      8 * β * N / L ^ 2 * Real.sqrt ((G.μ N L a β).real {ω | W1 G N L a β ω ≠ 0}) ∧
    G.fs N L a β⁻¹ ≤ 4 * Real.sqrt ((G.μ N L a β).real {ω | W1 G N L a β ω ≠ 0})

/-- Theorem 4.5(a) (`thm:normal-finite`): probability ≤ expected nonzero-cycle count ≤ P_*. -/
def ThmNormalFinitePartAStatement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β → epsEx N L a < 1 → fug N L a β < 1 →
    1 ≤ gammaStar N L a β * L →
    G.μ N L a β {ω | G.W N L a β ω ≠ 0} ≤
      ∫⁻ ω, (windingCount G N L a β ω : ℝ≥0∞) ∂(G.μ N L a β) ∧
    ∫⁻ ω, (windingCount G N L a β ω : ℝ≥0∞) ∂(G.μ N L a β) ≤
      ENNReal.ofReal (pStar N L a β)

/-- Theorem 4.5(b) (`thm:normal-finite`): response and variance estimates, as printed. -/
def ThmNormalFinitePartBStatement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β → epsEx N L a < 1 → fug N L a β < 1 →
    1 ≤ gammaStar N L a β * L →
    MemLp (W1 G N L a β) 2 (G.μ N L a β) ∧
    0 ≤ G.fs N L a β⁻¹ ∧
    G.fs N L a β⁻¹ ≤ 4 * Real.sqrt ((G.μ N L a β).real {ω | W1 G N L a β ω ≠ 0}) ∧
    4 * Real.sqrt ((G.μ N L a β).real {ω | W1 G N L a β ω ≠ 0}) ≤
      4 * Real.sqrt (pStar N L a β) ∧
    variance (W1 G N L a β) (G.μ N L a β) ≤ 8 * β * N / L ^ 2 * Real.sqrt (pStar N L a β)

/-- Theorem 4.5 (`thm:normal-finite`), parts (a) and (b) with every constant. -/
def ThmNormalFiniteStatement (G : TorusGas) : Prop :=
  ThmNormalFinitePartAStatement G ∧ ThmNormalFinitePartBStatement G

end SFLean.Normal
