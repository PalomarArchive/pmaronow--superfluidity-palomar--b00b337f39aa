module

public import SFLean.Full.Response.PathTraceNodes
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! The two differentiations use real MGFs and untwisted translated heat traces. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Response
open SFLean.Full.Operators SFLean.Full.Defs

def scalarMGF (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (s : ℝ) : ℝ :=
  ∫ x, Real.exp (s * firstWinding N L x) ∂Paths.bose N L a (inverseTemperature T)

def overlapAxis {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (T : Temperature) (s : ℝ) : ℂ :=
  ∑' k, overlapTraceTerm B (inverseTemperature T) (axialTwist (2 * T.val⁻¹ * s / L.val)) k

def PathMGFJets (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) : Prop :=
  IsProbabilityMeasure (Paths.bose N L a (inverseTemperature T)) ∧
  MemLp (firstWinding N L) 2 (Paths.bose N L a (inverseTemperature T)) ∧
  Integrable (fun x => firstWinding N L x ^ 2) (Paths.bose N L a (inverseTemperature T)) ∧
  (∀ s, Integrable (fun x => Real.exp (s * firstWinding N L x))
    (Paths.bose N L a (inverseTemperature T))) ∧
  ContDiff ℝ 2 (scalarMGF N L a T) ∧
  HasDerivAt (scalarMGF N L a T)
    (∫ x, firstWinding N L x ∂Paths.bose N L a (inverseTemperature T)) 0 ∧
  HasDerivAt (deriv (scalarMGF N L a T))
    (∫ x, firstWinding N L x ^ 2 ∂Paths.bose N L a (inverseTemperature T)) 0

def PathMGFDifferentiationStatement : Prop :=
  Winding.ThmIdSubgaussianStatement →
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty → PathMGFJets N L a T

def SpectralMGFEquality {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (T : Temperature) : Prop :=
  ∀ s : ℝ, (((torusPartition N L a T 0).toReal * scalarMGF N L a T s : ℝ) : ℂ) =
    (Real.exp (T.val⁻¹ * N * s ^ 2 / L.val ^ 2) : ℂ) * overlapAxis B T s

def PathSpectralMGFEqualityStatement : Prop :=
  Winding.ThmIdSubgaussianStatement →
  TorusBoseTraceIdentityStatement physicalRawLaw physicalBoseKernel →
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    ∀ (B : EnergyBlocks N L a), PathMGFJets N L a T →
      OverlapTrace B (inverseTemperature T) → SpectralMGFEquality B T

def MomentumTraceSummabilityStatement : Prop :=
  GroupedWeightedHeatStatement → TorusHeatTraceStatement →
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    ∀ (B : EnergyBlocks N L a), SpectralBlocks B → HermitianMomenta B → MomentumEnergyBound B →
      ∀ j : ℕ, j ≤ 2 → Summable (momentumTerm B (inverseTemperature T) j)

def FiniteMomentumSquarePositiveStatement : Prop :=
  ∀ d (P : Matrix (Fin d) (Fin d) ℂ), P.IsHermitian → 0 ≤ (Matrix.trace (P ^ 2)).re

def FiniteTraceJetsStatement : Prop :=
  ∀ d (P : Matrix (Fin d) (Fin d) ℂ) (c : ℂ),
    ContDiff ℝ 2 (fun s : ℝ => Matrix.trace (NormedSpace.exp (((s : ℂ) * c) • P))) ∧
    HasDerivAt (fun s : ℝ => Matrix.trace (NormedSpace.exp (((s : ℂ) * c) • P)))
      (c * Matrix.trace P) 0 ∧
    HasDerivAt (deriv (fun s : ℝ => Matrix.trace (NormedSpace.exp (((s : ℂ) * c) • P))))
      (c ^ 2 * Matrix.trace (P ^ 2)) 0

def OverlapJets {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (T : Temperature) : Prop :=
  overlapAxis B T 0 = ((torusPartition N L a T 0).toReal : ℂ) ∧
  ContDiff ℝ 2 (overlapAxis B T) ∧
  HasDerivAt (overlapAxis B T)
    (Complex.I * ((2 * T.val⁻¹ / L.val * (torusPartition N L a T 0).toReal *
      momentumMoment B T 1 : ℝ) : ℂ)) 0 ∧
  HasDerivAt (deriv (overlapAxis B T))
    ((-4 * (T.val⁻¹) ^ 2 / L.val ^ 2 * (torusPartition N L a T 0).toReal *
      momentumMoment B T 2 : ℝ) : ℂ) 0

def OverlapSeriesJetsStatement : Prop :=
  FiniteTraceJetsStatement → GroupedWeightedHeatStatement → TorusHeatTraceStatement →
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    ∀ (B : EnergyBlocks N L a), SpectralBlocks B → HermitianMomenta B → MomentumEnergyBound B →
      ((torusPartition N L a T 0).toReal : ℂ) = blockPartition B (inverseTemperature T) 0 →
      (∀ j : ℕ, j ≤ 2 → Summable (momentumTerm B (inverseTemperature T) j)) → OverlapJets B T

def TwistedPartitionJets {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (T : Temperature) : Prop :=
  ContDiff ℝ 2 (fun s => (torusPartition N L a T (axialTwist s)).toReal) ∧
  HasDerivAt (fun s => (torusPartition N L a T (axialTwist s)).toReal)
    (-2 * T.val⁻¹ / L.val * (torusPartition N L a T 0).toReal * momentumMoment B T 1) 0 ∧
  HasDerivAt (deriv (fun s => (torusPartition N L a T (axialTwist s)).toReal))
    ((-2 * T.val⁻¹ * N / L.val ^ 2 + 4 * (T.val⁻¹) ^ 2 / L.val ^ 2 *
      momentumMoment B T 2) * (torusPartition N L a T 0).toReal) 0

def TwistedPartitionJetsStatement : Prop :=
  FiniteTraceJetsStatement →
  ∀ N L a T (B : EnergyBlocks N L a), SpectralBlocks B → HermitianMomenta B →
    BlockSeriesC2 B (inverseTemperature T) →
    (∀ ϑ, ((torusPartition N L a T ϑ).toReal : ℂ) = blockPartition B (inverseTemperature T) ϑ) →
    (∀ j : ℕ, j ≤ 2 → Summable (momentumTerm B (inverseTemperature T) j)) →
      TwistedPartitionJets B T

def MGFJetComparisonStatement : Prop :=
  ∀ N L a T (B : EnergyBlocks N L a), 0 < (torusPartition N L a T 0).toReal →
    PathMGFJets N L a T → OverlapJets B T → SpectralMGFEquality B T →
      (((∫ x, firstWinding N L x ∂Paths.bose N L a (inverseTemperature T)) : ℝ) : ℂ) =
        Complex.I * ((2 * T.val⁻¹ / L.val * momentumMoment B T 1 : ℝ) : ℂ) ∧
      (∫ x, firstWinding N L x ^ 2 ∂Paths.bose N L a (inverseTemperature T)) =
        2 * T.val⁻¹ * N / L.val ^ 2 - 4 * (T.val⁻¹) ^ 2 / L.val ^ 2 * momentumMoment B T 2

def FreeEnergyCurvatureStatement : Prop :=
  ∀ (T : Temperature) (Z : ℝ → ℝ) (q : ℝ), (∀ s, 0 < Z s) → ContDiff ℝ 2 Z →
    HasDerivAt Z 0 0 → HasDerivAt (deriv Z) q 0 →
      HasDerivAt (deriv (fun s => -T.val * Real.log (Z s))) (-T.val * q / Z 0) 0

end SFLean.Full.Response
