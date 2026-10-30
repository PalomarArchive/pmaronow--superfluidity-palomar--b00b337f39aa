module

public import SFLean.Full.Area.AlgebraProofs
public import SFLean.Full.Area.SeriesLimitNodes
public import SFLean.Full.Area.Targets
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-! Summation and moment assembly for N2--N3, with every analytic leaf explicit. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Area
open SFLean.Full.Defs.Paths

theorem wiener_moment_pass (hfinite : WienerFiniteMomentPassStatement)
    (hmean : WienerLimitMeanCovarianceStatement) (htail : WienerLimitTailEnergyStatement) :
    WienerMomentPassStatement := by
  intro hconv hD hO
  have hf := hfinite hconv hD hO
  obtain ⟨hm, hc⟩ := hmean hconv hf
  exact ⟨hm, hc, htail hconv hf⟩

theorem integral_norm_sq_trace {μ : Measure Noise3} {f : Noise3 → R3} (hf : MemLp f 2 μ) :
    (∫ ξ, ‖f ξ‖^2 ∂μ) = ∑ i : Fin 3, ∫ ξ, (f ξ i)^2 ∂μ := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integral_finsetSum Finset.univ (fun i _ => (hf.eval_piLp i).integrable_sq)

theorem increment_norms_of_moments
    (h : ∀ m : ℕ, MemLp (fun ξ => areaIncrement m 0 (seriesPath ξ)) 2 noise3Law ∧
      (∫ ξ, areaIncrement m 0 (seriesPath ξ) ∂noise3Law) = 0 ∧
      ∀ i j : Fin 3,
        (∫ ξ, areaIncrement m 0 (seriesPath ξ) i * areaIncrement m 0 (seriesPath ξ) j
          ∂noise3Law) = (1/8 : ℝ)*(1/2 : ℝ)^m*delta i j) :
    ∀ m : ℕ, MemLp (fun ξ => areaIncrement m 0 (seriesPath ξ)) 2 noise3Law ∧
      (∫ ξ, ‖areaIncrement m 0 (seriesPath ξ)‖^2 ∂noise3Law) = (3/8 : ℝ)*(1/2 : ℝ)^m := by
  intro m
  refine ⟨(h m).1, ?_⟩
  rw [integral_norm_sq_trace (h m).1]
  simp only [pow_two, (h m).2.2, delta, ite_true, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem assemble_wiener
    (hseries : GaussianSeriesStatement) (hborel : AreaBorelStatement)
    (hpathinc : AreaIncrementIdentityStatement)
    (hpoly : PolygonReferenceStatement) (hgrid : SeriesGridStatement)
    (hmid : SeriesMidpointStatement) (hcoarse : CoarseChordStatement)
    (hblocks : CoefficientBlocksStatement) (hincrement : SeriesIncrementStatement)
    (hchord : WienerChordMomentsStatement) (hmom : IncrementMomentsStatement)
    (hhead : IncrementHeadOrthogonalityStatement) (horth : IncrementOrthogonalityStatement)
    (hsum : SummableIncrementNormsStatement) (hlimit : SummationLimitStatement)
    (hpass : WienerMomentPassStatement) (hend : WienerEndpointOrthogonalityStatement) :
    WienerCoreStatement := by
  have hD := hmom hblocks hcoarse hgrid hincrement hmid hseries hpathinc hchord
  have hO := horth hhead hmom hblocks hcoarse hgrid hincrement hmid hseries hpathinc hchord
  have hnorm := increment_norms_of_moments hD
  have hconv := hlimit hborel (dyadic_reference hpoly dyadic_polygon) hseries hnorm (hsum hnorm)
  exact ⟨hconv, hpass hconv hD hO,
    hend hconv hhead hmom hchord hblocks hcoarse hgrid hincrement hmid hseries hpathinc⟩

end SFLean.Full.Area
