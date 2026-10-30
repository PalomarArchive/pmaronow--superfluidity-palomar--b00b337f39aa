module

public import SFLean.Full.Response.Vocabulary

@[expose] public section

/-! Exact block and winding response targets, with ordinary Mathlib definitions. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace SFLean.Full.Response
open SFLean.Full.Operators SFLean.Full.Defs

def LemIdBlocksConclusion {N : ℕ} {L : Length} {a : ℝ}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (B : EnergyBlocks N L a)
    (T : Temperature) : Prop :=
  IsTranslation U ∧ FormTranslationInvariant a U ∧ TranslationCommutes a U ∧
  SpectralBlocks B ∧ HermitianMomenta B ∧ TranslationBlocks U B ∧
  MomentumDerivatives B ∧ MomentumEnergyBound B ∧ TwistedBlockAction B ∧ BlockOperatorCore B ∧
  (∀ ϑ, torusPartition N L a T ϑ ≠ 0 ∧ torusPartition N L a T ϑ ≠ ⊤ ∧
    ((torusPartition N L a T ϑ).toReal : ℂ) = blockPartition B (inverseTemperature T) ϑ) ∧
  BlockSeriesC2 B (inverseTemperature T) ∧
  ContDiff ℝ 2 (torusFreeEnergyVector N L a T)

/-- Lemma 3.13 (`lem:id-blocks`), P:1436–1464. -/
def LemIdBlocksStatement : Prop :=
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    ∃ U B, LemIdBlocksConclusion (N := N) (L := L) (a := a) U B T

def PropIdWindingConclusion {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hN : 0 < N) (T : Temperature) : Prop :=
  IsProbabilityMeasure (Paths.bose N L a (inverseTemperature T)) ∧
  MemLp (firstWinding N L) 2 (Paths.bose N L a (inverseTemperature T)) ∧
  (∀ j : ℕ, j ≤ 2 → Summable (momentumTerm B (inverseTemperature T) j)) ∧
  (∫ s, firstWinding N L s ∂Paths.bose N L a (inverseTemperature T)) = 0 ∧
  momentumMoment B T 1 = 0 ∧ 0 ≤ momentumMoment B T 2 ∧
  windingVariance N L a T = 2 * T.val⁻¹ * N / L.val ^ 2 -
    4 * (T.val⁻¹) ^ 2 / L.val ^ 2 * momentumMoment B T 2 ∧
  ContDiff ℝ 2 (torusFreeEnergy N L a T) ∧
  HasDerivAt (deriv (torusFreeEnergy N L a T)) (T.val * windingVariance N L a T) 0 ∧
  superfluidFraction N hN L a T = L.val ^ 2 * windingVariance N L a T / (2 * T.val⁻¹ * N) ∧
  superfluidFraction N hN L a T = 1 - 2 / (N * T.val) * momentumMoment B T 2 ∧
  0 ≤ superfluidFraction N hN L a T ∧ superfluidFraction N hN L a T ≤ 1

/-- Proposition 3.14 (`prop:id-winding`), including the Gibbs momentum formula, P:1467–1494. -/
def PropIdWindingStatement : Prop :=
  ∀ N (hN : 0 < N), ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    ∃ U B, LemIdBlocksConclusion (N := N) (L := L) (a := a) U B T ∧
      PropIdWindingConclusion B hN T

/-- The scalar physical response, without auxiliary block witnesses in the conclusion. -/
def PollockCeperleyStatement : Prop :=
  ∀ N (hN : 0 < N), ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    (∀ ϑ, torusPartition N L a T ϑ ≠ 0 ∧ torusPartition N L a T ϑ ≠ ⊤) ∧
    ContDiff ℝ 2 (torusFreeEnergyVector N L a T) ∧
    ContDiff ℝ 2 (torusFreeEnergy N L a T) ∧
    MemLp (firstWinding N L) 2 (Paths.bose N L a (inverseTemperature T)) ∧
    HasDerivAt (deriv (torusFreeEnergy N L a T)) (T.val * windingVariance N L a T) 0 ∧
    superfluidFraction N hN L a T = L.val ^ 2 * windingVariance N L a T / (2 * T.val⁻¹ * N) ∧
    0 ≤ superfluidFraction N hN L a T ∧ superfluidFraction N hN L a T ≤ 1

def WindingResponsePackageStatement : Prop :=
  LemIdBlocksStatement ∧ PropIdWindingStatement ∧ PollockCeperleyStatement

end SFLean.Full.Response
