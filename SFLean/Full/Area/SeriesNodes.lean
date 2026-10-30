module

public import SFLean.Full.Area.AlgebraNodes

@[expose] public section

/-! N2--N3: independent Gaussian levels and a summable-increment construction.
No stochastic integration or martingale convergence result is an input.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Area
open SFLean.Full.Defs.Paths

def SeriesGridStatement : Prop :=
  GaussianSeriesStatement → ∀ᵐ ξ ∂noise3Law, ∀ (m : ℕ) (k : Fin (2^m+1)),
    seriesPath ξ (meshTime m k.val) =
      (meshTime m k.val).val • coefficient ξ (.inl ()) +
        ∑ n ∈ Finset.range m, vectorLevel n ξ (meshTime m k.val)

def SeriesMidpointStatement : Prop :=
  GaussianSeriesStatement → ∀ᵐ ξ ∂noise3Law, ∀ (m : ℕ) (k : Fin (2^m)),
    midpointResidual m (seriesPath ξ) k = amplitude m • coefficient ξ (.inr ⟨m,k⟩)

def CoarseChordStatement : Prop :=
  SeriesGridStatement → GaussianSeriesStatement → ∀ m : ℕ,
    ∃ F : (Head m → ℝ) → (Fin (2^m) → R3), Measurable F ∧
      ∀ᵐ ξ ∂noise3Law, chord m (seriesPath ξ) = F (headCoordinates m ξ)

def CoefficientBlocksStatement : Prop :=
  ∀ m : ℕ, noise3Law.map (fun ξ => (headCoordinates m ξ, detailCoordinates m ξ)) =
    (noise3Law.map (headCoordinates m)).prod (detailLaw m)

def SeriesIncrementStatement : Prop :=
  SeriesMidpointStatement → GaussianSeriesStatement → AreaIncrementIdentityStatement →
  ∀ᵐ ξ ∂noise3Law,
    singleLeftSum 0 0 (seriesPath ξ) = 0 ∧ ∀ m : ℕ,
      areaIncrement m 0 (seriesPath ξ) = (amplitude m/2) •
        ∑ k : Fin (2^m), cross3 (coefficient ξ (.inr ⟨m,k⟩)) (chord m (seriesPath ξ) k)

def WienerChordMomentsStatement : Prop :=
  ∀ (m : ℕ) (k : Fin (2^m)),
    MemLp (fun ξ => chord m (seriesPath ξ) k) 2 noise3Law ∧
      ∀ i j : Fin 3,
        (∫ ξ, chord m (seriesPath ξ) k i * chord m (seriesPath ξ) k j ∂noise3Law) =
          (1/2 : ℝ)^m * delta i j

def IncrementMomentsStatement : Prop :=
  CoefficientBlocksStatement → CoarseChordStatement → SeriesGridStatement →
  SeriesIncrementStatement → SeriesMidpointStatement → GaussianSeriesStatement →
  AreaIncrementIdentityStatement → WienerChordMomentsStatement →
  ∀ m : ℕ, MemLp (fun ξ => areaIncrement m 0 (seriesPath ξ)) 2 noise3Law ∧
    (∫ ξ, areaIncrement m 0 (seriesPath ξ) ∂noise3Law) = 0 ∧
    ∀ i j : Fin 3,
      (∫ ξ, areaIncrement m 0 (seriesPath ξ) i * areaIncrement m 0 (seriesPath ξ) j
        ∂noise3Law) = (1/8 : ℝ)*(1/2 : ℝ)^m*delta i j

def IncrementHeadOrthogonalityStatement : Prop :=
  IncrementMomentsStatement → WienerChordMomentsStatement →
  CoefficientBlocksStatement → CoarseChordStatement → SeriesGridStatement →
  SeriesIncrementStatement → SeriesMidpointStatement → GaussianSeriesStatement →
  AreaIncrementIdentityStatement →
  ∀ (m : ℕ) (g : (Head m → ℝ) → ℝ), Measurable g →
    MemLp (fun ξ => g (headCoordinates m ξ)) 2 noise3Law →
    ∀ i : Fin 3, Integrable (fun ξ => areaIncrement m 0 (seriesPath ξ) i *
      g (headCoordinates m ξ)) noise3Law ∧
      (∫ ξ, areaIncrement m 0 (seriesPath ξ) i * g (headCoordinates m ξ) ∂noise3Law) = 0

def IncrementOrthogonalityStatement : Prop :=
  IncrementHeadOrthogonalityStatement → IncrementMomentsStatement →
  CoefficientBlocksStatement → CoarseChordStatement → SeriesGridStatement →
  SeriesIncrementStatement → SeriesMidpointStatement → GaussianSeriesStatement →
  AreaIncrementIdentityStatement → WienerChordMomentsStatement →
  ∀ (l m : ℕ), l < m → ∀ i j : Fin 3,
    Integrable (fun ξ => areaIncrement l 0 (seriesPath ξ) i *
      areaIncrement m 0 (seriesPath ξ) j) noise3Law ∧
      (∫ ξ, areaIncrement l 0 (seriesPath ξ) i * areaIncrement m 0 (seriesPath ξ) j
        ∂noise3Law) = 0

def SummableIncrementNormsStatement : Prop :=
  (∀ m : ℕ, MemLp (fun ξ => areaIncrement m 0 (seriesPath ξ)) 2 noise3Law ∧
    (∫ ξ, ‖areaIncrement m 0 (seriesPath ξ)‖^2 ∂noise3Law) = (3/8 : ℝ)*(1/2 : ℝ)^m) →
  ∀ᵐ ξ ∂noise3Law, Summable (fun m => ‖areaIncrement m 0 (seriesPath ξ)‖)

def WienerConvergenceStatement : Prop :=
  (∀ᵐ w ∂wiener3, w zeroTime = 0 ∧ ∀ a : R3,
    Tendsto (fun m => singleLeftSum m a w) atTop (𝓝 (singleArea a w))) ∧
  MemLp (singleArea 0) 2 wiener3 ∧
  Tendsto (fun m => eLpNorm (fun w => singleLeftSum m 0 w-singleArea 0 w) 2 wiener3)
    atTop (𝓝 0)

def SummationLimitStatement : Prop :=
  AreaBorelStatement → DyadicReferenceStatement → GaussianSeriesStatement →
  (∀ m : ℕ, MemLp (fun ξ => areaIncrement m 0 (seriesPath ξ)) 2 noise3Law ∧
    (∫ ξ, ‖areaIncrement m 0 (seriesPath ξ)‖^2 ∂noise3Law) = (3/8 : ℝ)*(1/2 : ℝ)^m) →
  (∀ᵐ ξ ∂noise3Law, Summable (fun m => ‖areaIncrement m 0 (seriesPath ξ)‖)) →
  WienerConvergenceStatement

def WienerExactMomentsStatement : Prop :=
  (∫ w, singleArea 0 w ∂wiener3) = 0 ∧
  (∀ i j : Fin 3, Integrable (fun w => singleArea 0 w i * singleArea 0 w j) wiener3 ∧
    (∫ w, singleArea 0 w i * singleArea 0 w j ∂wiener3) = (1/4 : ℝ)*delta i j) ∧
  (∀ m : ℕ, Integrable (fun w => ‖singleArea 0 w-singleLeftSum m 0 w‖^2) wiener3 ∧
    (∫ w, ‖singleArea 0 w-singleLeftSum m 0 w‖^2 ∂wiener3) = (3/4 : ℝ)*(1/2 : ℝ)^m)

def WienerCovarianceMatrixStatement : Prop :=
  covariance wiener3 (singleArea 0) = fun i j => (1/4 : ℝ)*delta i j

def WienerMomentPassStatement : Prop :=
  WienerConvergenceStatement →
  (∀ m : ℕ, MemLp (fun ξ => areaIncrement m 0 (seriesPath ξ)) 2 noise3Law ∧
    (∫ ξ, areaIncrement m 0 (seriesPath ξ) ∂noise3Law) = 0 ∧
    ∀ i j : Fin 3,
      (∫ ξ, areaIncrement m 0 (seriesPath ξ) i * areaIncrement m 0 (seriesPath ξ) j
        ∂noise3Law) = (1/8 : ℝ)*(1/2 : ℝ)^m*delta i j) →
  (∀ (l m : ℕ), l < m → ∀ i j : Fin 3,
    Integrable (fun ξ => areaIncrement l 0 (seriesPath ξ) i *
      areaIncrement m 0 (seriesPath ξ) j) noise3Law ∧
      (∫ ξ, areaIncrement l 0 (seriesPath ξ) i * areaIncrement m 0 (seriesPath ξ) j
        ∂noise3Law) = 0) → WienerExactMomentsStatement

def WienerEndpointOrthogonalityStatement : Prop :=
  WienerConvergenceStatement → IncrementHeadOrthogonalityStatement →
  IncrementMomentsStatement → WienerChordMomentsStatement →
  CoefficientBlocksStatement → CoarseChordStatement → SeriesGridStatement →
  SeriesIncrementStatement → SeriesMidpointStatement → GaussianSeriesStatement →
  AreaIncrementIdentityStatement →
  ∀ g : R3 → ℝ, Measurable g → MemLp (fun w => g (w oneTime)) 2 wiener3 →
    Integrable (fun w => g (w oneTime) • singleArea 0 w) wiener3 ∧
      (∫ w, g (w oneTime) • singleArea 0 w ∂wiener3) = 0

end SFLean.Full.Area
