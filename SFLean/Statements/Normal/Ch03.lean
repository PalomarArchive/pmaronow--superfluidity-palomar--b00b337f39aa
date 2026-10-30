module

public import SFLean.Statements.Normal.Model
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Chapter 3 consequences in L4; edaf382. Integrability accompanies every real moment.
Upper variance bounds include L² membership, so the real variance has its intended meaning. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Normal

/-- Lemma 3.9 (`lem:id-moments`), torus exponential-integrability conclusion. -/
def LemIdMomentsTorusStatement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β → ∀ r : ℝ, 0 ≤ r →
    Integrable (fun ω => Real.exp (r * ‖realWind (G.W N L a β ω)‖)) (G.μ N L a β)

/-- Theorem 3.10 (`thm:id-subgaussian`): integrable exponentials and L² linear functionals. -/
def ThmIdIntegrabilityStatement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β → ∀ u : R3,
    Measurable (fun ω => dot u (G.W N L a β ω)) ∧
    MemLp (fun ω => dot u (G.W N L a β ω)) 2 (G.μ N L a β) ∧
    ∀ t : ℝ, Integrable (fun ω => Real.exp (t * dot u (G.W N L a β ω))) (G.μ N L a β)

/-- Theorem 3.10, (3.24) (`eq:id-var-bound`), upper variance estimate for all u. -/
def ThmIdVarBoundStatement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β → ∀ u : R3,
    MemLp (fun ω => dot u (G.W N L a β ω)) 2 (G.μ N L a β) ∧
    evariance (fun ω => dot u (G.W N L a β ω)) (G.μ N L a β) ≤
      ENNReal.ofReal (sigmaSq N L β * sqNorm u)

/-- Theorem 3.10 (`thm:id-subgaussian`), mean zero and covariance isotropy.
Reading: W₁ is index 0; the last identity includes every direction, without a unit restriction. -/
def ThmIdIsotropyStatement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β →
    (∀ i : Fin 3, Integrable (fun ω => (G.W N L a β ω i : ℝ)) (G.μ N L a β) ∧
      ∫ ω, (G.W N L a β ω i : ℝ) ∂(G.μ N L a β) = 0) ∧
    (∀ i j : Fin 3,
      Integrable (fun ω => (G.W N L a β ω i : ℝ) * (G.W N L a β ω j : ℝ)) (G.μ N L a β) ∧
      covariance (fun ω => (G.W N L a β ω i : ℝ)) (fun ω => (G.W N L a β ω j : ℝ))
        (G.μ N L a β) = if i = j then variance (W1 G N L a β) (G.μ N L a β) else 0) ∧
    ∀ u : R3, Integrable (fun ω => dot u (G.W N L a β ω) ^ 2) (G.μ N L a β) ∧
      ∫ ω, dot u (G.W N L a β ω) ^ 2 ∂(G.μ N L a β) =
        variance (W1 G N L a β) (G.μ N L a β) * sqNorm u

/-- Corollary 3.11, (3.26) (`eq:id-tails`): two-sided tails, Gamma moments, and fourth moment. -/
def CorIdTailMomentsStatement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β → ∀ u : R3, sqNorm u = 1 →
    (∀ r : ℝ, 0 ≤ r → (G.μ N L a β).real {ω | r ≤ |dot u (G.W N L a β ω)|} ≤
      2 * Real.exp (-r ^ 2 / (2 * sigmaSq N L β))) ∧
    (∀ p : ℝ, 0 < p → Integrable (fun ω => |dot u (G.W N L a β ω)| ^ p) (G.μ N L a β) ∧
      ∫⁻ ω, ENNReal.ofReal (|dot u (G.W N L a β ω)| ^ p) ∂(G.μ N L a β) ≤
        ENNReal.ofReal (p * (2 * sigmaSq N L β) ^ (p / 2) * Real.Gamma (p / 2))) ∧
    ∫⁻ ω, ENNReal.ofReal (dot u (G.W N L a β ω) ^ 4) ∂(G.μ N L a β) ≤
      ENNReal.ofReal (16 * sigmaSq N L β ^ 2)

/-- Corollary 3.11, (3.27) (`eq:id-pz`): Paley--Zygmund lower tail at positive v. -/
def CorIdPzStatement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β → ∀ u : R3, sqNorm u = 1 → ∀ v : ℝ,
    0 < v → v ≤ variance (W1 G N L a β) (G.μ N L a β) →
    v ^ 2 / (64 * sigmaSq N L β ^ 2) ≤
      (G.μ N L a β).real {ω | Real.sqrt (v / 2) ≤ |dot u (G.W N L a β ω)|}

/-- Corollary 3.11 (`cor:id-tails`), both printed displays and the fourth moment. -/
def CorIdTailsStatement (G : TorusGas) : Prop := CorIdTailMomentsStatement G ∧ CorIdPzStatement G

/-- Proposition 3.14 (`prop:id-winding`), only the response bounds 0 ≤ fs ≤ 1 used in L4. -/
def PropIdWindingBoundsStatement (G : TorusGas) : Prop :=
  ∀ N L a β, Std G N L a β → 0 ≤ G.fs N L a β⁻¹ ∧ G.fs N L a β⁻¹ ≤ 1

end SFLean.Normal
