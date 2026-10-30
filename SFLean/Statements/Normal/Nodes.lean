module

public import SFLean.Statements.Normal.Analysis
public import SFLean.Statements.Normal.Ch03
public import SFLean.Statements.Normal.Ch04
public import SFLean.Statements.Normal.Ch01
public import SFLean.Imports.Normal.Bundle
public import SFLean.Imports.Normal.Ch01

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! L4 proof-node contracts, manuscript edaf382. Every dependency is an explicit argument.
All node propositions are defined here. Analysis.lean supplies only their vocabulary;
the aliases keep the original node index. No proof file is imported by another node.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace SFLean.Normal

/-- Node N1a/N3a, Theorem 3.10 and Corollary 3.11 (`thm:id-subgaussian`, `cor:id-tails`):
scalar MGF conversion, second moment, tails, and Gamma moments. Port of probe P4. -/
def NodeScalarStatement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ),
    (∀ c : ℝ≥0, Measurable X →
      (∀ t : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (c * t ^ 2 / 2))) → HasSubgaussianMGF X c μ) ∧
    (∀ c : ℝ≥0, HasSubgaussianMGF X c μ →
      Integrable (fun ω => X ω ^ 2) μ ∧ ∫ ω, X ω ^ 2 ∂μ ≤ c) ∧
    (∀ c : ℝ≥0, HasSubgaussianMGF X c μ → ∀ r : ℝ, 0 ≤ r →
      μ.real {ω | r ≤ |X ω|} ≤ 2 * Real.exp (-r ^ 2 / (2 * c))) ∧
    (∀ c : ℝ≥0, Measurable X → HasSubgaussianMGF X c μ → 0 < (c : ℝ) →
      ∀ p : ℝ, 0 < p → ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ ≤
        ENNReal.ofReal (p * (2 * c) ^ (p / 2) * Real.Gamma (p / 2)))

/-- Node N6, Theorem 4.5 proof (`thm:normal-finite`): shell cardinality, geometric series,
and the full nonzero lattice sum. Port of P3. -/
def NodeN6Statement : Prop :=
  (∀ n : ℕ, 1 ≤ n → (Lattice.shell n).card = 24 * n ^ 2 + 2) ∧
  (∀ q : ℝ, 0 ≤ q → q < 1 → HasSum (fun n : ℕ => (n : ℝ) ^ 2 * q ^ n)
    (q * (1 + q) / (1 - q) ^ 3)) ∧
  ∀ c : ℝ, 0 < c →
    ∑' k : Z3, (if k = 0 then 0 else ENNReal.ofReal (Real.exp (-c * eucl k))) ≤
      ENNReal.ofReal (26 * (Real.exp (-c) * (1 + Real.exp (-c)) / (1 - Real.exp (-c)) ^ 3))

/-- Node N7a, Theorems 4.5 and 1.5 proofs (`thm:normal-finite`, `thm:main-normal`):
explicit rational bounds. Port of P1. -/
def NodeNumericsStatement : Prop :=
  (26 * (1 + Real.exp (-1)) / (1 - Real.exp (-1)) ^ 3 ≤ (140.9 : ℝ)) ∧
  ((1.342 : ℝ) * 140.9 < 190) ∧ (36 * Real.pi * Real.sqrt 2 < 160) ∧
  ((38 / 3 : ℝ) * (2 : ℝ) ^ (1 / 6 : ℝ) / (1 - 1.6e-4) ≤ 14.3) ∧
  (4 * Real.sqrt 190 < 57) ∧
  ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
    Real.exp (0.143 * ε) ≤ 1 + 0.165 * ε ∧
    1 + (Real.sqrt 2 - 1) * ε ≤ (1 + ε) ^ (1 / 2 : ℝ) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1.6e-4 * ε → (1 - x)⁻¹ ≤ 1 + 0.00017 * ε) ∧
    (1 + 0.00017 * ε) * (1 + 0.165 * ε) ≤ 1 + 0.17 * ε

/-- Node N7b, Theorem 4.5 proof (`thm:normal-finite`): zeta series and its complex link. Port P2. -/
def NodeZetaStatement : Prop :=
  Summable (fun m : ℕ => ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ))) ∧
  (∑' m : ℕ, ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) < 1.342) ∧
  (riemannZeta (5 / 2 : ℂ)).re < 1.342

/-- Node N9a, Theorem 1.5 proof (`thm:main-normal`): the first three rpow steps. Port P7. -/
def NodeDensityStatement : Prop :=
  (∀ ε ρ ρL T : ℝ, 0 < ε → 0 < ρ → 0 ≤ ρL →
    ρL ≤ (1 + ε) ^ (1 / 2 : ℝ) * ρ → tHi ε ρ ≤ T →
      ρL * lam T⁻¹ ^ 3 ≤ (1 + ε)⁻¹) ∧
  (∀ ε ρ ρL a : ℝ, 0 < ε → ε ≤ 1 → 0 < ρ → 0 < a →
    ρL ≤ (1 + ε) ^ (1 / 2 : ℝ) * ρ → ρ * a ^ 3 ≤ (ε / 100) ^ 3 →
      36 * Real.pi * ρL * a ^ 3 ≤ 1.6e-4 * ε ^ 3) ∧
  ∀ β ρL a : ℝ, 0 < β → 0 < ρL → 0 < a →
    β * ρL * a = (ρL * lam β ^ 3) ^ (2 / 3 : ℝ) * (ρL * a ^ 3) ^ (1 / 3 : ℝ) /
      (4 * Real.pi)

/-- Node N11a, Theorem 1.5 proof (`thm:main-normal`): antitonicity and decay. Port P8. -/
def NodeDecayStatement : Prop :=
  (∀ c b s₁ s₂ : ℝ, 0 < c → 0 < b → c / b ≤ s₁ → s₁ ≤ s₂ →
    s₂ ^ c * Real.exp (-b * s₂) ≤ s₁ ^ c * Real.exp (-b * s₁)) ∧
  ∀ c b : ℝ, 0 < b → Tendsto (fun s : ℝ => s ^ c * Real.exp (-b * s)) atTop (𝓝 0)

/-- Node N12a, Corollary 1.4 proof (`cor:main-winding-scaling`): uniform fourth moments pass
to a weak limit, products are integrable, and their integrals converge. Port P6. -/
def NodeN12Statement : Prop :=
  ∀ (ν : ℕ → ProbabilityMeasure CoordinateLaw.R3) (ν' : ProbabilityMeasure CoordinateLaw.R3),
    Tendsto ν atTop (𝓝 ν') → ∀ M : ℝ, 0 ≤ M →
    (∀ k, ∫⁻ x, ENNReal.ofReal (CoordinateLaw.S x ^ 2) ∂(ν k : Measure CoordinateLaw.R3) ≤
      ENNReal.ofReal M) →
    (∫⁻ x, ENNReal.ofReal (CoordinateLaw.S x ^ 2) ∂(ν' : Measure CoordinateLaw.R3) ≤
      ENNReal.ofReal M) ∧
    ∀ i j : Fin 3,
      Integrable (fun x => x i * x j) (ν' : Measure CoordinateLaw.R3) ∧
      (∀ k, Integrable (fun x => x i * x j) (ν k : Measure CoordinateLaw.R3)) ∧
      Tendsto (fun k => ∫ x, x i * x j ∂(ν k : Measure CoordinateLaw.R3)) atTop
        (𝓝 (∫ x, x i * x j ∂(ν' : Measure CoordinateLaw.R3)))


/-- N1a/N3a, Theorem 3.10 and Corollary 3.11 (`thm:id-subgaussian`, `cor:id-tails`), analytic scalar node from P4. -/
def NodeN1aStatement : Prop := NodeScalarStatement
/-- N7a, Theorem 4.5 (`thm:normal-finite`), rational constants from P1. -/
def NodeN7aStatement : Prop := NodeNumericsStatement
/-- N7b, Theorem 4.5 (`thm:normal-finite`), zeta bound from P2. -/
def NodeN7bStatement : Prop := NodeZetaStatement
/-- N9a, Theorem 1.5 (`thm:main-normal`), density arithmetic from P7. -/
def NodeN9aStatement : Prop := NodeDensityStatement
/-- N11a, Theorem 1.5 (`thm:main-normal`), monotonicity from P8. -/
def NodeN11aStatement : Prop := NodeDecayStatement

/-- N1b, Lemma 3.9 and Theorem 3.10 (`lem:id-moments`, `eq:id-var-bound`):
lift the scalar MGF analysis to winding, obtain L², radial integrability and 0 ≤ fs ≤ 1. -/
def NodeN1Statement (G : TorusGas) : Prop :=
  NodeScalarStatement → BasicStatement G → Thm310MGFStatement G → PCStatement G →
    ThmIdIntegrabilityStatement G ∧ ThmIdVarBoundStatement G ∧
      LemIdMomentsTorusStatement G ∧ PropIdWindingBoundsStatement G

/-- N2, Theorem 3.10 (`thm:id-subgaussian`): signed-permutation invariance implies zero mean,
isotropic covariance, and all directional second moments. -/
def NodeN2Statement (G : TorusGas) : Prop :=
  BasicStatement G → Thm310SymStatement G → ThmIdIntegrabilityStatement G → ThmIdIsotropyStatement G

/-- N3b, Corollary 3.11 (`cor:id-tails`): scalar tails/Gamma moments lifted to directions,
the fourth moment specialized, and the Paley--Zygmund argument. -/
def NodeN3Statement (G : TorusGas) : Prop :=
  NodeScalarStatement → BasicStatement G → Thm310MGFStatement G →
    ThmIdIntegrabilityStatement G → ThmIdIsotropyStatement G → CorIdTailsStatement G

/-- N4, Lemma 4.4 (`lem:normal-response`): indicator Cauchy--Schwarz and the response identity. -/
def NodeN4Statement (G : TorusGas) : Prop :=
  BasicStatement G → PCStatement G → ThmIdIntegrabilityStatement G →
    ThmIdIsotropyStatement G → CorIdTailMomentsStatement G → LemNormalResponseStatement G

/-- N5, Lemma 4.1 (`lem:normal-ratio`): monotone insertion factor, telescoping ratios,
and domain induction beginning at zero particles. -/
def NodeN5Statement (G : TorusGas) : Prop :=
  BasicStatement G → DomainMonoStatement G → Lemma41Statement G →
    LemNormalRatioConsequenceStatement G ∧ NormalDomainStatement G

/-- N7c, Theorem 4.5 proof (`thm:normal-finite`): heat-kernel scaling and AM--GM separation.
Reading: all divisions and logarithms have positive denominators and arguments. -/
def NodeN7cStatement : Prop :=
  (∀ (m : ℕ) (L β : ℝ) (k : Z3), 1 ≤ m → 0 < L → 0 < β →
    L ^ 3 * heat (m * β) (L ^ 2 * zsq k) =
      (L / lam β) ^ 3 * (m : ℝ) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(L ^ 2 * zsq k) / (4 * m * β))) ∧
  ∀ (m : ℕ) (L β z : ℝ) (k : Z3), 1 ≤ m → 0 < L → 0 < β → z ∈ Ioo 0 1 →
    z ^ m * Real.exp (-(L ^ 2 * zsq k) / (4 * m * β)) ≤
      z ^ ((m : ℝ) / 2) * Real.exp (-(Real.sqrt (Real.log (1 / z) / (2 * β)) * L * eucl k))

/-- N8, Theorem 4.5 (`thm:normal-finite`): cycle-integral bound and finite-phase assembly.
The difficult nonnegative sum rearrangements live here, not in the final assembly. -/
def NodeN8Statement (G : TorusGas) : Prop :=
  NodeN6Statement → NodeNumericsStatement → NodeZetaStatement → NodeN7cStatement →
    NormalImports G → LemNormalRatioConsequenceStatement G → LemNormalResponseStatement G →
      PropIdWindingBoundsStatement G → ThmNormalFiniteStatement G

/-- N9b, Theorem 1.5 proof (`thm:main-normal`): complete activity and decay-rate chain
at every fixed positive box size, using P1/P7's numerical inequalities. -/
def NodeN9Statement : Prop :=
  NodeNumericsStatement → NodeDensityStatement →
  ∀ (ε a ρ : ℝ) (N : ℕ) (L T : ℝ), 0 < ε → ε ≤ 1 → 0 < a → 0 < ρ →
    1 ≤ N → 0 < L → ρ * a ^ 3 ≤ (ε / 100) ^ 3 →
    rhoL N L ≤ (1 + ε) ^ (1 / 2 : ℝ) * ρ → tHi ε ρ ≤ T →
      epsEx N L a < 1 ∧
      152 * Real.pi / 3 * (T⁻¹ * rhoL N L * a / (1 - epsEx N L a)) ≤ 0.143 * ε ∧
      0 < fug N L a T⁻¹ ∧ fug N L a T⁻¹ ≤ (1 + ε) ^ (-(1 / 2 : ℝ)) ∧
      fug N L a T⁻¹ < 1 ∧
      Real.sqrt (T * Real.log (1 + ε)) / 2 ≤ gammaStar N L a T⁻¹ ∧
      (L / lam T⁻¹) ^ 3 = (L ^ 2 * T / (4 * Real.pi)) ^ (3 / 2 : ℝ)

/-- N10, Theorem 1.5 (`thm:main-normal`): choose L₀ before T, establish nonempty domains,
and apply Theorem 4.5 with its exact constants. -/
def NodeN10Statement (G : TorusGas) : Prop :=
  NormalImports G → NormalDomainStatement G → ThmNormalFiniteStatement G →
    NodeNumericsStatement → NodeDensityStatement → NodeN9Statement →
    ∀ ε a ρ N L, NormalRegime ε a ρ N L → MainNormalBounds G ε a ρ N L

/-- N11b, Theorem 1.5 (`thm:main-normal`): uniform response and variance limits.
The variance estimate keeps the factor ρ_L L/T from (3.32). -/
def NodeN11Statement (G : TorusGas) : Prop :=
  NormalImports G → NodeDecayStatement → ∀ ε a ρ N L, NormalRegime ε a ρ N L →
    MainNormalBounds G ε a ρ N L → MainNormalUniform G ε a ρ N L

/-- N12b, Corollary 1.4 proof (`cor:main-winding-scaling`): convert the coordinate-law UI
lemma to Euclidean observables and arbitrary probability carriers; include first moments. -/
def NodeN12bStatement : Prop :=
  NodeN12Statement → ∀ {Ω : Type} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ k, IsProbabilityMeasure (μ k)] (X : ℕ → Ω → R3)
    {Ω' : Type} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν] (Y : Ω' → R3),
    TendstoInDistribution X atTop Y μ ν → ∀ M : ℝ, 0 ≤ M →
    (∀ k, ∫⁻ ω, ENNReal.ofReal (‖X k ω‖ ^ 4) ∂(μ k) ≤ ENNReal.ofReal M) →
      (∀ i, Integrable (fun ω => Y ω i) ν ∧
        (∀ k, Integrable (fun ω => X k ω i) (μ k)) ∧
        Tendsto (fun k => ∫ ω, X k ω i ∂(μ k)) atTop (𝓝 (∫ ω, Y ω i ∂ν))) ∧
      ∀ i j, Integrable (fun ω => Y ω i * Y ω j) ν ∧
        (∀ k, Integrable (fun ω => X k ω i * X k ω j) (μ k)) ∧
        Tendsto (fun k => ∫ ω, X k ω i * X k ω j ∂(μ k)) atTop
          (𝓝 (∫ ω, Y ω i * Y ω j ∂ν))

/-- N13a, Corollary 1.4 (`cor:main-winding-scaling`): scaled MGF and uniform p-moments.
No size limit is needed for these two assertions, only density convergence and positive boxes. -/
def NodeN13UpperStatement (G : TorusGas) : Prop :=
  BasicStatement G → Thm310MGFStatement G → CorIdTailMomentsStatement G →
    WindingScalingMomentBoundStatement G ∧
    ∀ a ρ T : ℝ, 0 < a → 0 < ρ → 0 < T → ∀ N L,
      (∀ k, Std G (N k) (L k) a T⁻¹) →
      Tendsto (fun k => rhoL (N k) (L k)) atTop (𝓝 ρ) → WindingScalingUpper G a ρ T N L

/-- N13b, Corollary 1.4 (`cor:main-winding-scaling`): pass isotropic covariance to the
limit and apply the eventual Theorem 1.1 lower bound. Size limits are explicit in this node. -/
def NodeN13Statement (G : TorusGas) : Prop :=
  NodeN12Statement → NodeN12bStatement → BasicStatement G → PCStatement G →
    ThmIdVarBoundStatement G → ThmIdIsotropyStatement G →
    ∀ c0 c1 κT α0 : ℝ, Thm11Statement G c0 c1 κT α0 →
    ∀ a ρ T, WindingScalingRegime c0 κT α0 a ρ T → ∀ N L,
      (∀ k, Std G (N k) (L k) a T⁻¹) → Tendsto N atTop atTop → Tendsto L atTop atTop →
      Tendsto (fun k => rhoL (N k) (L k)) atTop (𝓝 ρ) →
      WindingScalingUpper G a ρ T N L → WindingScalingLimits G c1 a ρ T N L

/-- N13c, Corollary 1.4 (`cor:main-winding-scaling`), unresolved literal-reading obligation.
This is isolated for referee adjudication: no proof follows from the thermodynamic import
for constant sequences. It must not be silently conflated with N13b. -/
def NodeN13PrintedStatement (G : TorusGas) : Prop :=
  ∀ c0 c1 κT α0 : ℝ, Thm11Statement G c0 c1 κT α0 →
    CorMainWindingScalingStatementV2 G c0 c1 κT α0 →
      CorMainWindingScalingStatement G c0 c1 κT α0

/-- N14a, non-vacuity for Theorem 1.5 (`thm:main-normal`): a normal-import model with
positive partition functions on the explicit dilute sequence N=(k+1)³,L=k+1,a=1/1000.
The winding is zero in this model; all normal-phase imports must hold simultaneously. -/
def NodeN14aStatement : Prop :=
  ∃ G : TorusGas, NormalImports G ∧
    (∀ N L a β, Std G N L a β → ∀ᵐ ω ∂(G.μ N L a β), G.W N L a β ω = 0) ∧
    NormalRegime 1 (1 / 1000) 1 (fun k => (k + 1) ^ 3) (fun k => (k : ℝ) + 1) ∧
    ∀ k, G.adm ((k + 1) ^ 3) ((k : ℝ) + 1) (1 / 1000)

/-- N14b, non-vacuity for Corollary 1.4 (`cor:main-winding-scaling`): a sub-Gaussian and
Theorem 1.1 import model with a strictly positive temperature window and nonzero limit covariance.
Only the four Chapter 3 imports and Theorem 1.1 are required for this separate model. -/
def NodeN14bStatement : Prop :=
  ∃ (G : TorusGas) (c0 c1 α0 a ρ T : ℝ) (N : ℕ → ℕ) (L : ℕ → ℝ),
    BasicStatement G ∧ Thm310MGFStatement G ∧ Thm310SymStatement G ∧ PCStatement G ∧
    Thm11Statement G c0 c1 (1 / 16) α0 ∧
    WindingScalingRegime c0 (1 / 16) α0 a ρ T ∧
    (∀ k, Std G (N k) (L k) a T⁻¹) ∧ Tendsto N atTop atTop ∧ Tendsto L atTop atTop ∧
    Tendsto (fun k => rhoL (N k) (L k)) atTop (𝓝 ρ) ∧
    ∃ (ν : Measure R3) (hν : IsProbabilityMeasure ν),
      (letI := hν
       ∃ hprob : ∀ k, IsProbabilityMeasure (G.μ (N k) (L k) a T⁻¹),
         letI := hprob
         TendstoInDistribution (fun k => scaledWind G (N k) (L k) a T⁻¹ ρ)
           atTop (fun x : R3 => x) (fun k => G.μ (N k) (L k) a T⁻¹) ν) ∧
      WindingLimitHolds c1 a ρ ν (fun x : R3 => x) ∧
      0 < ∫ x, (x 0) ^ 2 ∂ν

end SFLean.Normal
