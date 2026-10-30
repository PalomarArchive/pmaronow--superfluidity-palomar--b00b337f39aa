module

public import SFLean.Full.NCRI.RescalingNodes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Proved physical, rotation-uniform coordinate bounds from scalar choices and scaled estimates. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

theorem dilute_nonempty (hPack : PackingStatement) (Ω : Set R3) (N : ℕ) (L : Length)
    (a : ℝ) (hΩ : geometric Ω) (ha : 0 < a) (hsize : 0 < size Ω)
    (hdil : density Ω N L*a^3 ≤ 1/50) : (configuration Ω N L a).Nonempty := by
  apply hPack Ω L a N hΩ ha
  have hvol : 0 < L.val^3*size Ω := mul_pos (pow_pos L.property 3) hsize
  have heq : (N : ℝ) = density Ω N L*(L.val^3*size Ω) := by
    unfold density
    field_simp [L.property.ne', hsize.ne']
  have hpi : 0 < 4*Real.pi/3 := by positivity
  calc
    (N : ℝ)*(4*Real.pi/3)*a^3 =
        (density Ω N L*a^3)*(L.val^3*size Ω)*(4*Real.pi/3) := by rw [heq]; ring
    _ ≤ (1/50)*(L.val^3*size Ω)*(4*Real.pi/3) := by gcongr
    _ < L.val^3*size Ω := by nlinarith [Real.pi_lt_d4]

theorem physical_coordinate_family (s : Spatial) (hs : spatialRanges s)
    (hVolume : VolumeStatement) (hBall : InteriorBallStatement)
    (hShape : ShapeRotationStatement) (hBallRotate : BallRotationStatement)
    (hHeight : HeightBoundsStatement) (hThreshold : CommonThresholdStatement)
    (hPack : PackingStatement) (hConfigRotate : RotatedConfigurationStatement)
    (hConfigScale : ConfigurationDilationStatement) (hDilation : DilationVarianceStatement)
    (hScalar : ScalarRescalingStatement) (hPower : PhysicalPowerStatement)
    (hNormalize : PhysicalNormalizationStatement) (hScaled : ScaledFamilyStatement s) :
    ∀ Ω : Set R3, geometric Ω → ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧
      CoordinateWindowStatement s Ω c₀ c₁ := by
  obtain ⟨δ, hδ, Dmin, hDmin, hTmin, Csharp, hCs, H₀, hsc⟩ := hScaled
  intro Ω hΩ
  obtain ⟨x, R, hR, hball⟩ := hBall Ω hΩ
  have hα : 0 < s.alpha0 := by linarith [hs.1]
  have hsize := (hVolume Ω hΩ).2.2
  have hc : 0 < containerConstant R Csharp δ.val := by
    have hcg : 0 < gainConstant := by norm_num [gainConstant]
    unfold containerConstant
    exact div_pos (mul_pos (sq_pos_of_pos hcg) (pow_pos hR 5))
      (mul_pos (mul_pos (by norm_num) hCs) δ.property)
  let c₀ := physicalConstant0 s Dmin
  let c₁ := containerConstant R Csharp δ.val / s.alpha0 ^ (9/8 : ℝ)
  have hc₀ : 0 < c₀ := by
    dsimp [c₀, physicalConstant0]
    exact lt_min (div_pos (pow_pos hα 3) (by positivity)) (by norm_num)
  have hc₁ : 0 < c₁ := div_pos hc (Real.rpow_pos_of_pos hα _)
  refine ⟨c₀, hc₀, c₁, hc₁, ?_⟩
  intro a ρ₁ ρ₂ ha hρ₁ hρ₁₂ hsmall
  obtain ⟨K₀, hK₀, hKvolume⟩ := hThreshold hShape hHeight Ω R δ H₀ hΩ hR
  obtain ⟨L₀, hL₀, hchoice⟩ := hScalar s hs.1 δ Dmin hδ hDmin hTmin Ω hsize K₀ hK₀
    a ρ₁ ρ₂ ha hρ₁ hρ₁₂ hsmall
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL N hd T hT
  have hρ : 0 < density Ω N L := hρ₁.trans_le hd.1
  have hN := density_positive_particle Ω N L hsize hρ
  have hdil : density Ω N L*a^3 ≤ 1/50 := by
    have hmax : c₀ ≤ (1/100 : ℝ) := min_le_right _ _
    have hsmall' := (mul_le_mul_of_nonneg_right hd.2 (pow_nonneg ha.le 3)).trans hsmall
    linarith
  have hcfg := dilute_nonempty hPack Ω N L a hΩ ha hsize hdil
  obtain ⟨K, u, hu, hK, hLK, hDeq, hD, hDD, hA, hTK, hβ, har⟩ := hchoice L hL N hd T hT
  have hLen : scaleLength u hu L = latticeLength K := by
    apply Subtype.ext
    dsimp [scaleLength, latticeLength]
    apply (div_eq_iff hu.ne').2
    simpa [mul_comm] using hLK
  let α := rescaledAlpha Ω N L a u
  let Ts := scaleTemperature u hu T
  let D := density Ω N (latticeLength K)
  have hDpos : 0 < D := by dsimp [D]; linarith
  have hpow := hPower s a (density Ω N L) D (containerConstant R Csharp δ.val)
    hα ha hρ hDpos hDD hc.le
  refine ⟨hcfg, ?_⟩
  intro Q hQ
  obtain ⟨hΩQ, hsizeQ, hshapeQ⟩ := hShape Ω Q hΩ
  have hρQ : ∀ J : Length, density (rotate Q Ω) N J = density Ω N J := by
    intro J
    simp only [density, hsizeQ]
  have hcfgQ := hConfigRotate Ω N L a Q hcfg
  have hcfgSc := (hConfigScale (rotate Q Ω) N L a u hu).1 hcfgQ
  rw [hLen] at hcfgSc
  have hscaled : scaledConditions s (rotate Q Ω) N K α Ts δ Dmin := by
    refine ⟨hN, hA, ?_, ?_, ?_, ?_⟩
    · simpa only [hρQ] using hD
    · change u^2*T.val ≤ _
      simpa only [hρQ] using hTK
    · exact hβ
    · rw [hρQ, har]
      exact hcfgSc
  have he3 := hsc (rotate Q Ω) hΩQ (Q x) R hR (hBallRotate Ω x R Q hball)
    K (hKvolume K hK Q) N α Ts hscaled
  rw [hρQ, har] at he3
  have hDil := hDilation (rotate Q Ω) N L a T hΩQ hN ha hcfgQ u hu e3
  rw [hLen] at hDil
  have hnorm := hNormalize (containerConstant R Csharp δ.val) D u T.val L.val K.val
    (density Ω N L) hu T.property hDpos hDeq hLK
  calc
    c₁*(density Ω N L*a^3) ^ (3/8 : ℝ)*(density Ω N L*L.val^5)/T.val
        ≤ (containerConstant R Csharp δ.val*D ^ (-(3/4) : ℝ))*
            (density Ω N L*L.val^5)/T.val := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow (mul_nonneg hρ.le (pow_nonneg L.property.le 5)))
              T.property.le
    _ = u^4*(containerConstant R Csharp δ.val*D ^ (1/4 : ℝ)*Ts.val⁻¹*(K.val : ℝ)^5) :=
      hnorm.symm
    _ ≤ u^4*directionalVariance (rotate Q Ω) N (latticeLength K) (a/u) Ts e3 :=
      mul_le_mul_of_nonneg_left he3 (pow_nonneg hu.le 4)
    _ = directionalVariance (rotate Q Ω) N L a T e3 := hDil.symm

end SFLean.Full.NCRI
