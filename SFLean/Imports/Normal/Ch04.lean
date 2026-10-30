module

public import SFLean.Statements.Normal.Model

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Chapter 4 imports, edaf382: insertion, cycles, and integrated bridge sectors. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SFLean.Normal

/-- Lemma 4.1 proof (`lem:normal-ratio`): deleting particles preserves nonemptiness.
Reading: the domain is abstract here, so the elementary geometric fact is an explicit import. -/
def DomainMonoStatement (G : TorusGas) : Prop :=
  ∀ N j L a, j ≤ N → G.adm N L a → G.adm j L a

/-- Lemma 4.1, (4.2) (`eq:normal-ratio`): insertion estimate and nonemptiness, as printed.
The telescoping consequence is proved in L4 rather than imported. -/
def Lemma41Statement (G : TorusGas) : Prop :=
  ∀ (j : ℕ) (L a β : ℝ), 1 ≤ j → 0 < L → 0 < a → 0 < β →
    G.adm (j - 1) L a → epsJ j L a < 1 → G.adm j L a ∧
    G.Z (j - 1) L a β ≤ j * lam β ^ 3 / (L ^ 3 * (1 - epsJ j L a)) *
      Real.exp (152 * Real.pi / 3 * (β * ((j : ℝ) - 1) * a / ((1 - epsJ j L a) * L ^ 3))) *
        G.Z j L a β

/-- Lemma 4.2 (`lem:normal-cycles`): canonical cycle inequality for measurable nonnegative F.
Reading: the integrated bridge is exactly the measure used in Lemma 4.3(i). -/
def Lemma42Statement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β → ∀ F : ∀ m, G.Loop m L β → ℝ≥0∞,
    (∀ m, Measurable (F m)) →
    ∫⁻ ω, ((G.cycles N L a β ω).map (fun c => F c.1 c.2)).sum ∂(G.μ N L a β) ≤
      ∑ m ∈ Finset.Icc 1 N, ENNReal.ofReal (G.Z (N - m) L a β / (m * G.Z N L a β)) *
        ∫⁻ ℓ, F m ℓ ∂(G.bridge m L β)

/-- Lemma 4.3(i) (`lem:normal-sectors`): winding-sector masses and measurable winding.
Reading: duration is mβ; only positive integer m is used by this target. -/
def Lemma43iStatement (G : TorusGas) : Prop :=
  ∀ (m : ℕ) (L β : ℝ), 1 ≤ m → 0 < L → 0 < β → Measurable (G.loopWind m L β) ∧
    ∀ k : Z3, G.bridge m L β {ℓ | G.loopWind m L β ℓ = k} =
      ENNReal.ofReal (L ^ 3 * heat (m * β) (L ^ 2 * zsq k))

/-- Lemma 4.3(ii) (`lem:normal-sectors`): winding is the sum of cycle windings.
Reading: the closing-path condition holds almost everywhere under the Bose law. -/
def Lemma43iiStatement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β → ∀ᵐ ω ∂(G.μ N L a β),
    G.W N L a β ω = ((G.cycles N L a β ω).map (fun c => G.loopWind c.1 L β c.2)).sum

end SFLean.Normal
