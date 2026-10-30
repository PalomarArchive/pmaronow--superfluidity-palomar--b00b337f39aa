module

public import SFLean.Full.Area.SeriesNodes

@[expose] public section

/-! Second-level split of N3: finite pairs, limit moments, and the exact tail. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Area
open SFLean.Full.Defs.Paths

def incrementMomentData : Prop :=
  ∀ m : ℕ, MemLp (fun ξ => areaIncrement m 0 (seriesPath ξ)) 2 noise3Law ∧
    (∫ ξ, areaIncrement m 0 (seriesPath ξ) ∂noise3Law) = 0 ∧
    ∀ i j : Fin 3,
      (∫ ξ, areaIncrement m 0 (seriesPath ξ) i * areaIncrement m 0 (seriesPath ξ) j
        ∂noise3Law) = (1/8 : ℝ)*(1/2 : ℝ)^m*delta i j
def incrementPairData : Prop :=
  ∀ (l m : ℕ), l < m → ∀ i j : Fin 3,
    Integrable (fun ξ => areaIncrement l 0 (seriesPath ξ) i *
      areaIncrement m 0 (seriesPath ξ) j) noise3Law ∧
      (∫ ξ, areaIncrement l 0 (seriesPath ξ) i * areaIncrement m 0 (seriesPath ξ) j
        ∂noise3Law) = 0

def WienerFiniteMomentsStatement : Prop :=
  (∀ m : ℕ, MemLp (singleLeftSum m 0) 2 wiener3 ∧
    (∫ w, singleLeftSum m 0 w ∂wiener3) = 0) ∧
  ∀ (l m : ℕ), l ≤ m → ∀ i j : Fin 3,
    Integrable (fun w => singleLeftSum l 0 w i * singleLeftSum m 0 w j) wiener3 ∧
      (∫ w, singleLeftSum l 0 w i * singleLeftSum m 0 w j ∂wiener3) =
        (1/4 : ℝ)*(1-(1/2 : ℝ)^l)*delta i j

def WienerFiniteMomentPassStatement : Prop :=
  WienerConvergenceStatement → incrementMomentData → incrementPairData → WienerFiniteMomentsStatement

def WienerLimitMeanCovarianceStatement : Prop :=
  WienerConvergenceStatement → WienerFiniteMomentsStatement →
  (∫ w, singleArea 0 w ∂wiener3) = 0 ∧
  ∀ i j : Fin 3, Integrable (fun w => singleArea 0 w i * singleArea 0 w j) wiener3 ∧
    (∫ w, singleArea 0 w i * singleArea 0 w j ∂wiener3) = (1/4 : ℝ)*delta i j

def WienerLimitTailEnergyStatement : Prop :=
  WienerConvergenceStatement → WienerFiniteMomentsStatement →
  ∀ m : ℕ, Integrable (fun w => ‖singleArea 0 w-singleLeftSum m 0 w‖^2) wiener3 ∧
    (∫ w, ‖singleArea 0 w-singleLeftSum m 0 w‖^2 ∂wiener3) = (3/4 : ℝ)*(1/2 : ℝ)^m

end SFLean.Full.Area
