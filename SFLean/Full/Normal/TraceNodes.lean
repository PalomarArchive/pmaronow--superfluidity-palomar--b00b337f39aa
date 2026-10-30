module

public import SFLean.Full.Normal.FrameNodes
public import SFLean.Full.Normal.Targets
public import SFLean.Full.Operators.FormAssembly

@[expose] public section

/-! Step 5 uses a positive spectral heat trace, never the algebraic trace of an infinite space. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Normal
open SFLean.Full.Operators

def DistinguishedClosedFormStatement : Prop :=
  ∀ n L a, IsClosedForm (distinguishedDomain n L a) kinetic ∧
    FormPairLaws (distinguishedDomain n L a) kineticPair kinetic

def DistinguishedCompactStatement : Prop :=
  ∀ n L a, HasCompactFormEmbedding (distinguishedDomain n L a)

def DistinguishedCarrierStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a → (torusAllowed (n + 1) L a).Nonempty →
    InfiniteFormDimensionStatement (distinguishedDomain n L a)

def DistinguishedSpectrumStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a → (torusAllowed (n + 1) L a).Nonempty →
    (∃ u, IsMinmaxEigenfamily (distinguishedDomain n L a) kinetic kineticPair u) ∧
    ∀ β : ℝ, 0 < β → 0 < distinguishedHeat n L a β ∧ distinguishedHeat n L a β ≠ ⊤

def DistinguishedMinmaxBridgeStatement : Prop :=
  ∀ n L, Operators.MinmaxSpectrumStatement
    (H := TorusL2 (n + 1) L) (ι := Direction (n + 1))

def DistinguishedFreeHeatStatement : Prop :=
  ∀ n L a β, 0 < β → distinguishedHeat n L a β ≤ Operators.freeTorusHeat (n + 1) L β

def DistinguishedSpectrumAssemblyStatement : Prop :=
  DistinguishedClosedFormStatement → DistinguishedCompactStatement →
    DistinguishedCarrierStatement → DistinguishedMinmaxBridgeStatement →
      DistinguishedFreeHeatStatement → Operators.GaussianLatticeHeatStatement → DistinguishedSpectrumStatement

def SpectralJensenStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a β : ℝ), 0 < a → 0 < β →
    (torusAllowed (n + 1) L a).Nonempty →
    ∀ u ∈ distinguishedDomain n L a, ‖scalar u‖ = 1 →
      Real.exp (-β * kinetic u) ≤
        (inner ℂ (scalar u)
          (heatOperator (distinguishedDomain n L a) kinetic kineticPair β (scalar u))).re

def FrameHeatTraceStatement : Prop :=
  InsertionDomainStatement → DistinguishedSpectrumStatement → TrialDomainStatement → FrameBoundStatement →
    ∀ (n : ℕ), 0 < n → ∀ (L : Length) (a β : ℝ), 0 < a → 0 < β →
    exclusion n L a < 1 → (torusAllowed n L a).Nonempty →
      (∑' k, ∑' p : Fin 3 → ℤ, ENNReal.ofReal (trialHeat n L a β k p)) ≤
        ENNReal.ofReal ((distinguishedHeat n L a β).toReal / (1 - exclusion n L a))

def distinguishedEigenJet (n : ℕ) (L : Length) (a : ℝ) : ℕ → TorusJet (n + 1) L :=
  spectralJets (distinguishedDomain n L a) kinetic kineticPair

def distinguishedWeight (n : ℕ) (L : Length) (a β : ℝ) (r : ℕ) : ℝ≥0∞ :=
  heatWeight β (minmax scalar (distinguishedDomain n L a) kinetic r)

def DistinguishedHeatExpansionStatement : Prop :=
  DistinguishedSpectrumStatement → ∀ (n : ℕ) (L : Length) (a β : ℝ), 0 < a → 0 < β →
    (torusAllowed (n + 1) L a).Nonempty → ∀ u : physicalSpace (distinguishedDomain n L a),
      ENNReal.ofReal ((inner ℂ (u : TorusL2 (n + 1) L)
        (heatOperator (distinguishedDomain n L a) kinetic kineticPair β u)).re) =
      ∑' r, distinguishedWeight n L a β r *
        ENNReal.ofReal (‖inner ℂ (u : TorusL2 (n + 1) L) (scalar (distinguishedEigenJet n L a r))‖ ^ 2)

def HeatFrameTonelliStatement : Prop :=
  InsertionDomainStatement → DistinguishedSpectrumStatement → FrameBoundStatement →
    ∀ (n : ℕ), 0 < n → ∀ (L : Length) (a β : ℝ), 0 < a → 0 < β →
    exclusion n L a < 1 → (torusAllowed n L a).Nonempty →
      (∑' k, ∑' p : Fin 3 → ℤ, ∑' r, distinguishedWeight n L a β r *
        ENNReal.ofReal (‖inner ℂ (scalar (trialJet n L a k p))
          (scalar (distinguishedEigenJet n L a r))‖ ^ 2)) ≤
        ENNReal.ofReal ((distinguishedHeat n L a β).toReal / (1 - exclusion n L a))

def PoissonHeatIdentityStatement : Prop :=
  ∀ (L : Length) (β : ℝ), 0 < β → freeHeat L β ≠ ⊤ ∧
    freeHeat L β = ENNReal.ofReal (L.val ^ 3 / SFLean.Normal.lam β ^ 3) *
      ∑' k : Fin 3 → ℤ,
        ENNReal.ofReal (Real.exp (-L.val ^ 2 * SFLean.Normal.zsq k / (4 * β)))

def FreeHeatLowerStatement : Prop :=
  ∀ (L : Length) (β : ℝ), 0 < β → freeHeat L β ≠ ⊤ ∧
    L.val ^ 3 / SFLean.Normal.lam β ^ 3 ≤ (freeHeat L β).toReal

def OneParticleHeatStatement : Prop :=
  ∀ (L : Length) (a β : ℝ), 0 < a → 0 < β → canonicalHeat 1 L a β = freeHeat L β

def ThermalInsertionStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (L : Length) (a β : ℝ), 0 < a → 0 < β →
    exclusion n L a < 1 → (torusAllowed n L a).Nonempty →
      canonicalZ n L a β * (L.val ^ 3 / SFLean.Normal.lam β ^ 3) *
        Real.exp (-β * gradientCost n L a) ≤
          (distinguishedHeat n L a β).toReal / (1 - exclusion n L a)

def ThermalInsertionAssemblyStatement : Prop :=
  InsertionDomainStatement → OldSpectrumStatement → TrialDomainStatement → TrialEnergyStatement →
    DistinguishedSpectrumStatement → SpectralJensenStatement → FrameHeatTraceStatement →
    FrameBoundStatement → FreeHeatLowerStatement → ThermalInsertionStatement

/-- The labeled positive kernel has exactly the frozen all-time killing and bridge normalization. -/
def BosePermutationTraceStatement : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (L : Length) (a : ℝ) (β : Defs.Paths.Duration),
    0 < a → (torusAllowed N L a).Nonempty →
    canonicalHeat N L a β.val = (N.factorial : ℝ≥0∞)⁻¹ *
      ∑ σ : Equiv.Perm (Fin N),
        ∫⁻ X in torusAllowed N L a,
          Defs.Paths.killedKernel N L a β X (torusPermute σ X) ∂torusLaw N L

def DistinguishedPermutationTraceStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ) (β : Defs.Paths.Duration),
    0 < a → (torusAllowed (n + 1) L a).Nonempty →
    distinguishedHeat n L a β.val = (n.factorial : ℝ≥0∞)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n),
        ∫⁻ Z in torusAllowed (n + 1) L a,
          Defs.Paths.killedKernel (n + 1) L a β Z (oldPermute σ Z) ∂torusLaw (n + 1) L

def PartialBoseTraceComparisonStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a β : ℝ), 0 < a → 0 < β →
    (torusAllowed (n + 1) L a).Nonempty →
    (distinguishedHeat n L a β).toReal ≤ (n + 1 : ℕ) * canonicalZ (n + 1) L a β

def PositivePermutationComparisonStatement : Prop :=
  BosePermutationTraceStatement → DistinguishedPermutationTraceStatement →
    SFLean.Full.Operators.TorusHeatTraceStatement → PartialBoseTraceComparisonStatement

end SFLean.Full.Normal
