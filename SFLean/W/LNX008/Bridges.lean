module

public import SFLean.W.LNX008.Geometry
public import SFLean.W.PATH008.KernelMeasurable

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LNX008

open SFLean.Full.NCRI
open SFLean.Full.Defs.Paths (Start Direction Noise euclideanPaths normalizedEuclideanBridge
  euclideanBridge heatDensity endpointWeight independentNoise)

theorem sqrt_time_scale (s : ℝ) (hs : 0 < s) (t u : Duration)
    (htu : t.val = s^2 * u.val) : Real.sqrt (2*t.val) = s * Real.sqrt (2*u.val) := by
  rw [htu, show 2 * (s^2 * u.val) = s^2 * (2*u.val) by ring,
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs, abs_of_pos hs]

theorem euclideanPaths_scale (N : ℕ) (s : ℝ) (hs : 0 < s) (t u : Duration)
    (htu : t.val = s^2 * u.val) (X Y : Start N) (ω : Direction N → Noise) :
    scalePath N s (euclideanPaths N u X Y ω) =
      euclideanPaths N t (scaleConfiguration N s X) (scaleConfiguration N s Y) ω := by
  ext v i c
  change s * (X i c + v.val * (Y i c - X i c) +
    Real.sqrt (2*u.val) * SFLean.Full.Defs.Paths.bridge (ω (i,c)) v) =
      s * X i c + v.val * (s * Y i c - s * X i c) +
        Real.sqrt (2*t.val) * SFLean.Full.Defs.Paths.bridge (ω (i,c)) v
  rw [sqrt_time_scale s hs t u htu]
  ring

theorem normalizedBridge_scale (N : ℕ) (s : ℝ) (hs : 0 < s) (t u : Duration)
    (htu : t.val = s^2 * u.val) (X Y : Start N) :
    (normalizedEuclideanBridge N u X Y).map (scalePath N s) =
      normalizedEuclideanBridge N t (scaleConfiguration N s X) (scaleConfiguration N s Y) := by
  unfold normalizedEuclideanBridge
  rw [Measure.map_map (measurable_scalePath N s)
    (SFLean.Full.Defs.Paths.measurable_euclideanPaths N u X Y)]
  congr 1
  funext ω
  exact euclideanPaths_scale N s hs t u htu X Y ω

theorem heatDensity_scale (s : ℝ) (hs : 0 < s) (t u : Duration)
    (htu : t.val = s^2 * u.val) (d : R3) :
    heatDensity u d = s^3 * heatDensity t (s • d) := by
  have hp : (s^2 : ℝ) ^ (-3/2 : ℝ) = (s^3)⁻¹ := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
    norm_num [Real.rpow_neg hs.le]
  have hnorm : ‖s • d‖^2 / (4*t.val) = ‖d‖^2 / (4*u.val) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, htu]
    field_simp
  change (4*Real.pi*u.val)^(-3/2 : ℝ) * Real.exp (-‖d‖^2/(4*u.val)) =
    s^3 * ((4*Real.pi*t.val)^(-3/2 : ℝ) * Real.exp (-‖s • d‖^2/(4*t.val)))
  rw [show -‖s • d‖^2 / (4*t.val) = -‖d‖^2 / (4*u.val) by
    simpa only [neg_div] using congrArg Neg.neg hnorm]
  rw [htu, show 4*Real.pi*(s^2*u.val) = s^2*(4*Real.pi*u.val) by ring,
    Real.mul_rpow (z := (-3/2 : ℝ)) (sq_nonneg s)
      (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) u.property.le), hp]
  field_simp [hs.ne']

theorem endpointWeight_scale (N : ℕ) (s : ℝ) (hs : 0 < s) (t u : Duration)
    (htu : t.val = s^2 * u.val) (X Y : Start N) :
    endpointWeight N u X Y = jacobian N s *
      endpointWeight N t (scaleConfiguration N s X) (scaleConfiguration N s Y) := by
  unfold endpointWeight
  have he (i : Fin N) : heatDensity u (Y i - X i) =
      s^3 * heatDensity t (scaleConfiguration N s Y i - scaleConfiguration N s X i) := by
    simpa only [scaleConfiguration, Pi.smul_apply, smul_sub] using
      heatDensity_scale s hs t u htu (Y i - X i)
  simp_rw [he, ENNReal.ofReal_mul (by positivity : 0 ≤ s^3)]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [jacobian, pow_mul, ENNReal.ofReal_pow (by positivity : 0 ≤ s^3)]

theorem euclideanBridge_scale (N : ℕ) (s : ℝ) (hs : 0 < s) (t u : Duration)
    (htu : t.val = s^2 * u.val) (X Y : Start N) :
    (euclideanBridge N u X Y).map (scalePath N s) = jacobian N s •
      euclideanBridge N t (scaleConfiguration N s X) (scaleConfiguration N s Y) := by
  rw [euclideanBridge, Measure.map_smul _ (measurable_scalePath N s).aemeasurable,
    normalizedBridge_scale N s hs t u htu X Y,
    endpointWeight_scale N s hs t u htu X Y, mul_smul, euclideanBridge]

end SFLean.Full.W.LNX008
