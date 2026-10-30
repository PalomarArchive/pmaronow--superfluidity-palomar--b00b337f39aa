module

public import SFLean.Statements.Normal.Model

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Imports from Chapter 3, edaf382. Operator and path-space constructions are outside L4. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Normal

/-- Lemma 3.1 (`lem:id-trace`), Definition 3.7 (`def:id-path-measure`), and Chapter 4's
zero-particle convention: positive finite real Z and normalized path law. -/
def BasicStatement (G : TorusGas) : Prop :=
  (∀ N L a β, Std G N L a β → 0 < G.Z N L a β ∧ IsProbabilityMeasure (G.μ N L a β)) ∧
  (∀ L a β, 0 < L → 0 < a → 0 < β → G.adm 0 L a ∧ G.Z 0 L a β = 1)

/-- Theorem 3.10, (3.23) (`eq:id-mgf`), inequality only, with measurable winding.
Reading: the nonnegative integral also enforces finite exponential moments. -/
def Thm310MGFStatement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β → Measurable (G.W N L a β) ∧
    ∀ t : R3, ∫⁻ ω, ENNReal.ofReal (Real.exp (dot t (G.W N L a β ω))) ∂(G.μ N L a β) ≤
      ENNReal.ofReal (Real.exp (β * N * sqNorm t / L ^ 2))

/-- Theorem 3.10 (`thm:id-subgaussian`), signed-permutation invariance of winding law. -/
def Thm310SymStatement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β → ∀ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ),
    (G.μ N L a β).map (fun ω i => (s i : ℤ) * G.W N L a β ω (σ i)) =
      (G.μ N L a β).map (G.W N L a β)

/-- Proposition 3.14, (3.32) (`eq:id-pc`): Pollock--Ceperley identity, β converted to T. -/
def PCStatement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β →
    G.fs N L a β⁻¹ = β⁻¹ * L ^ 2 / (2 * N) * variance (W1 G N L a β) (G.μ N L a β)

end SFLean.Normal
