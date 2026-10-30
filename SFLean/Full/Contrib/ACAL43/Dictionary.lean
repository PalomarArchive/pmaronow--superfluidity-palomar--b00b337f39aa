module

public import SFLean.W.ACAL43.Partition

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.Contrib.ACAL43
open SFLean.Full.Entropy
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.ACAL43

/-- Both coordinate operators are fixed by the actual physical matrix coefficients. -/
def CoordinatePairRepresents (p : Parameters) (d : ThermalData p.geometry)
    (τ : State p.geometry p.N) (r : RelativePair (Hilbert ℕ)) : Prop :=
  (∀ i j, inner ℂ (coordinateBasis ℕ i) (r.first (coordinateBasis ℕ j)) =
    statePair τ (d.eigenjet p.N (fun _ => 0) i).1 (d.eigenjet p.N (fun _ => 0) j).1) ∧
  (∀ i j, inner ℂ (coordinateBasis ℕ i) (r.second (coordinateBasis ℕ j)) =
    statePair (gibbs p d p.N (fun _ => 0))
      (d.eigenjet p.N (fun _ => 0) i).1 (d.eigenjet p.N (fun _ => 0) j).1)

/-- Spectral completion on the physical Gibbs carrier, transported to countable coordinates. -/
def CoordinateSpectralPairStatement : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    ∀ τ : State p.geometry p.N, stateValid (radius p) univ τ →
      ∃ r : RelativePair (Hilbert ℕ), r.Valid (coordinateBasis ℕ) ∧
        r.secondBasis = coordinateBasis ℕ ∧ CoordinatePairRepresents p d τ r

/-- The positive-mass cell operator is the normalized square-root sandwich. -/
def PositionCellRepresents (p : Parameters) (d : ThermalData p.geometry)
    {k : ℕ} (G : Config p.N → ℝ) (a : Fin k → ℝ)
    (T : Fin k → Operator ℕ) : Prop :=
  ∀ i, 0 < profileMass (equilibriumLaw p d) G a i → ∀ m n,
    Integrable (fun X => star ((d.eigenjet p.N (fun _ => 0) m).1 X) *
      (d.eigenjet p.N (fun _ => 0) n).1 X)
      ((configLaw p.geometry p.N).restrict (profileCell G a i)) ∧
    inner ℂ (coordinateBasis ℕ m) (T i (coordinateBasis ℕ n)) =
      (Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight m) : ℂ) *
      (Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight n) : ℂ) *
      (∫ X in profileCell G a i,
        star ((d.eigenjet p.N (fun _ => 0) m).1 X) *
          (d.eigenjet p.N (fun _ => 0) n).1 X ∂configLaw p.geometry p.N) /
        (profileMass (equilibriumLaw p d) G a i : ℂ)

/-- Construct the actual cell densities and identify the two finite mixtures. -/
def PositionCellOperatorsStatement : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    SFLean.Full.Fix2.THM1.HalfKernelSquareRootStatementV2 p d →
    ∀ G : Config p.N → ℝ, Measurable G → symmetricReal p.N G →
    ∀ (k : ℕ) (a : Fin k → ℝ), Function.Injective a → range a = range G →
    ∀ τ : State p.geometry p.N, stateValid (radius p) univ τ →
      companionRelation p d G τ →
    ∀ r : RelativePair (Hilbert ℕ), r.Valid (coordinateBasis ℕ) →
      CoordinatePairRepresents p d τ r →
      ∃ T : Fin k → Operator ℕ, (∀ i, Density (coordinateBasis ℕ) (T i)) ∧
        PositionCellRepresents p d G a T ∧
        r.first = mixture (finiteTilt (profileMass (equilibriumLaw p d) G a) a) T ∧
        r.second = mixture (profileMass (equilibriumLaw p d) G a) T

/-- Preserve the implemented entropy and the closed physical kinetic form in coordinates. -/
def CoordinateThermodynamicsStatement : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    ∀ τ : State p.geometry p.N, stateValid (radius p) univ τ →
      finiteKinetic τ → finiteEntropy τ →
    ∀ r : RelativePair (Hilbert ℕ), r.Valid (coordinateBasis ℕ) →
      CoordinatePairRepresents p d τ r →
      FiniteEntropy (coordinateBasis ℕ) r.first ∧
      SFLean.Full.Entropy.entropy (coordinateBasis ℕ) r.first =
        SFLean.Full.Thermal.Energy.entropy τ ∧
      FiniteEnergy (coordinateBasis ℕ)
        (fun j => (spectralLevel p.geometry (radius p) p.N (fun _ => 0) j).toReal)
        r.first ∧
      energy (coordinateBasis ℕ)
        (fun j => (spectralLevel p.geometry (radius p) p.N (fun _ => 0) j).toReal)
        r.first = stateKinetic τ

end SFLean.Full.Contrib.ACAL43
