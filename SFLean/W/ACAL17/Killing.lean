module

public import SFLean.W.ACAL17.FreeHeat
public import SFLean.W.CYW010.Measures

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL17
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.ACAL17

theorem killedPointMass_le (R : Set Point) (s : SFLean.Full.Defs.Paths.Duration)
    (x y : Point) :
    killedPointMass R s x y ≤ ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity s
      (WithLp.toLp 2 y - WithLp.toLp 2 x)) := by
  unfold killedPointMass
  refine (measure_mono (subset_univ _)).trans_eq ?_
  rw [CYW010.bridge_mass]
  simp [SFLean.Full.Defs.Paths.endpointWeight]

theorem free_lift_sum (L : SFLean.Full.Operators.Length)
    (s : SFLean.Full.Defs.Paths.Duration) (x : Point) :
    (∑' k : Fin 3 → ℤ, ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity s
      (WithLp.toLp 2 (fun c => x c + L.val * (k c : ℝ)) - WithLp.toLp 2 x))) =
      freeDiagonal (.torus L) s := by
  have hL := L.property
  have hs := s.property
  have hn (k : Fin 3 → ℤ) :
      ‖(WithLp.toLp 2 (fun c => x c + L.val * (k c : ℝ)) :
        SFLean.Full.Defs.Paths.R3) - WithLp.toLp 2 x‖ ^ 2 =
        L.val ^ 2 * SFLean.Normal.zsq k := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [PiLp.sub_apply, SFLean.Normal.zsq, add_sub_cancel_left, mul_pow,
      Finset.mul_sum]
  have hp : 0 ≤ Real.rpow (4 * Real.pi * s.val) (-3 / 2 : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  simp_rw [SFLean.Full.Defs.Paths.heatDensity, hn]
  simp_rw [ENNReal.ofReal_mul hp]
  rw [ENNReal.tsum_mul_left]
  rw [freeDiagonal, (NIX018.PoissonHeatIdentityStatement_holds L s.val hs).2,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  · rw [rpow_neg_three_halves _ (by positivity)]
    dsimp [SFLean.Normal.lam]
    field_simp [ne_of_gt hL]
  · funext k
    congr 2
    ring

theorem killedDiagonal_le_freeDiagonal (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (x : Point) :
    killedDiagonal g O s x ≤ freeDiagonal g s := by
  cases g with
  | torus L =>
      change (∑' k : Fin 3 → ℤ,
        killedPointMass O s x (fun c => x c + L.val * (k c : ℝ))) ≤ _
      calc
        _ ≤ ∑' k : Fin 3 → ℤ, ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity s
            (WithLp.toLp 2 (fun c => x c + L.val * (k c : ℝ)) - WithLp.toLp 2 x)) :=
          ENNReal.tsum_le_tsum (fun k => killedPointMass_le O s x
            (fun c => x c + L.val * (k c : ℝ)))
        _ = _ := free_lift_sum L s x
  | container U =>
      simpa [killedDiagonal, freeDiagonal, SFLean.Full.Defs.Paths.heatDensity] using
        killedPointMass_le (U ∩ O) s x x

theorem killedDiagonal_ne_top (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (x : Point) :
    killedDiagonal g O s x ≠ ⊤ :=
  ne_top_of_le_ne_top (freeDiagonal_ne_top g s) (killedDiagonal_le_freeDiagonal g O s x)

theorem killedDiagonalTrace_le_free (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) :
    killedDiagonalTrace g O s ≤
      pointLaw g (physicalRegion g ∩ O) * freeDiagonal g s := by
  calc
    _ ≤ ∫⁻ _ in physicalRegion g ∩ O, freeDiagonal g s ∂pointLaw g :=
      lintegral_mono (killedDiagonal_le_freeDiagonal g O s)
    _ = _ := by simp [mul_comm]

theorem killedDiagonalTrace_bound (g : Geometry) (O : Set Point)
    (hO : pointLaw g (physicalRegion g ∩ O) ≠ ⊤)
    (a : ℝ) (ha : 0 < a) (t : SFLean.Full.Defs.Paths.Duration) :
    killedDiagonalTrace g O ⟨a * t.val, mul_pos ha t.property⟩ ≤
      ENNReal.ofReal ((4 * max 1 (Real.rpow a (-3 / 2 : ℝ))) * regionSize g O *
        (zeroMode g + Real.rpow t.val (-3 / 2 : ℝ))) := by
  refine (killedDiagonalTrace_le_free g O _).trans ?_
  have hmul : pointLaw g (physicalRegion g ∩ O) *
      freeDiagonal g ⟨a * t.val, mul_pos ha t.property⟩ ≤
      pointLaw g (physicalRegion g ∩ O) * ENNReal.ofReal
        ((4 * max 1 (Real.rpow a (-3 / 2 : ℝ))) *
          (zeroMode g + Real.rpow t.val (-3 / 2 : ℝ))) := by
    gcongr
    exact freeDiagonal_scaled_bound g a ha t
  refine hmul.trans_eq ?_
  rw [show pointLaw g (physicalRegion g ∩ O) = ENNReal.ofReal (regionSize g O) from
    (ENNReal.ofReal_toReal hO).symm]
  rw [← ENNReal.ofReal_mul (show 0 ≤ regionSize g O from ENNReal.toReal_nonneg)]
  congr 1
  ring

end SFLean.Full.W.ACAL17
