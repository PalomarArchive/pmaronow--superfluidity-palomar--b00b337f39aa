module

public import SFLean.Full.NCRI.Targets

@[expose] public section

/-! Proved all-axis, Rayleigh-infimum, and finite-volume inertia assembly. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

theorem norm_e3 : ‖e3‖ = 1 := by simp [e3]

theorem leastArea_lower (hRay : CovarianceRayleighStatement)
    (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature)
    (hΩ : geometric Ω) (hN : 1 ≤ N) (ha : 0 < a) (hcfg : (configuration Ω N L a).Nonempty)
    (b : ℝ) (hb : ∀ n : R3, ‖n‖ = 1 → b ≤ directionalVariance Ω N L a T n) :
    b ≤ leastArea Ω N L a T := by
  apply le_csInf
  · exact ⟨_, e3, norm_e3, rfl⟩
  · rintro v ⟨n, hn, rfl⟩
    rw [hRay Ω N L a T hΩ hN ha hcfg n]
    exact hb n hn

theorem leastArea_le (hRay : CovarianceRayleighStatement)
    (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature)
    (hΩ : geometric Ω) (hN : 1 ≤ N) (ha : 0 < a) (hcfg : (configuration Ω N L a).Nonempty)
    (n : R3) (hn : ‖n‖ = 1) : leastArea Ω N L a T ≤ directionalVariance Ω N L a T n := by
  have hbb : BddBelow {r | ∃ n : R3, ‖n‖ = 1 ∧
      r = SFLean.Full.Defs.Paths.rayleigh (covariance Ω N L a T) n} := by
    refine ⟨0, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    rw [hRay Ω N L a T hΩ hN ha hcfg v]
    exact ProbabilityTheory.variance_nonneg _ _
  have h := csInf_le hbb ⟨n, hn, rfl⟩
  rw [hRay Ω N L a T hΩ hN ha hcfg n] at h
  exact h

theorem density_positive_particle (Ω : Set R3) (N : ℕ) (L : Length)
    (_hsize : 0 < size Ω) (hρ : 0 < density Ω N L) : 1 ≤ N := by
  by_contra hn
  have hz : N = 0 := by omega
  simp [density, hz] at hρ

theorem all_axes_uniform (s : Spatial) (Ω : Set R3) (c₀ c₁ : ℝ)
    (hΩ : geometric Ω) (hVolume : VolumeStatement)
    (hRay : CovarianceRayleighStatement) (hRotate : DirectionalRotationStatement)
    (hAlign : AlignDirectionStatement) (hCoordinate : CoordinateWindowStatement s Ω c₀ c₁) :
    UniformAreaStatement s Ω c₀ c₁ := by
  intro a ρ₁ ρ₂ ha hρ₁ hρ₁₂ hsmall
  obtain ⟨L₀, hL₀, hwindow⟩ := hCoordinate a ρ₁ ρ₂ ha hρ₁ hρ₁₂ hsmall
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL N hd T hT
  obtain ⟨hcfg, hcoord⟩ := hwindow L hL N hd T hT
  have hρ : 0 < density Ω N L := hρ₁.trans_le hd.1
  have hN := density_positive_particle Ω N L (hVolume Ω hΩ).2.2 hρ
  have hall : ∀ n : R3, ‖n‖ = 1 →
      c₁*(density Ω N L*a^3) ^ (3/8 : ℝ) * (density Ω N L*L.val^5)/T.val ≤
        directionalVariance Ω N L a T n := by
    intro n hn
    obtain ⟨Q, hQ, hQn⟩ := hAlign n hn
    have hr := hRotate Ω N L a T Q hΩ hN ha hcfg hQ n
    rw [hQn] at hr
    rw [← hr]
    exact hcoord Q hQ
  have hl := leastArea_lower hRay Ω N L a T hΩ hN ha hcfg _ hall
  refine ⟨hcfg, ?_⟩
  unfold normalizedArea
  apply (le_div_iff₀ (mul_pos hρ (pow_pos L.property 5))).2
  have hh := (div_le_iff₀ T.property).mp hl
  nlinarith

theorem inertia_fraction_lower (hRay : CovarianceRayleighStatement)
    (hIdentity : RotationIdentityStatement) (hInertia : ClassicalInertiaStatement)
    (hVolume : VolumeStatement) (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (hΩ : geometric Ω) (hN : 1 ≤ N) (ha : 0 < a)
    (hcfg : (configuration Ω N L a).Nonempty) (c₁ : ℝ) (hc₁ : 0 < c₁)
    (hl : c₁*(density Ω N L*a^3) ^ (3/8 : ℝ) ≤
      normalizedArea Ω N L a T (density Ω N L))
    (n x₀ : R3) (hn : ‖n‖ = 1) :
    0 < classicalInertia Ω N L a T n x₀ ∧
    (2*c₁/(size Ω*radius Ω x₀^2))*(density Ω N L*a^3) ^ (3/8 : ℝ) ≤
      fraction Ω N L a T n x₀ := by
  have hs := (hVolume Ω hΩ).2.2
  have hnr : (0 : ℝ) < N := by exact_mod_cast hN
  have hρ : 0 < density Ω N L := div_pos hnr (mul_pos (pow_pos L.property 3) hs)
  obtain ⟨hR, hcl, hclUpper⟩ := hInertia Ω N L a T hΩ hN ha hcfg n x₀ hn
  have hid := (hIdentity Ω N L a T hΩ hN ha hcfg n x₀ hn).2.2
  have hmin := leastArea_le hRay Ω N L a T hΩ hN ha hcfg n hn
  have hpos : 0 < c₁*(density Ω N L*a^3) ^ (3/8 : ℝ) := by positivity
  have hbase : c₁*(density Ω N L*a^3) ^ (3/8 : ℝ) * (density Ω N L*L.val^5) ≤
      T.val*leastArea Ω N L a T := by
    exact (le_div_iff₀ (mul_pos hρ (pow_pos L.property 5))).mp hl
  have hden : density Ω N L * L.val^5 * (size Ω*radius Ω x₀^2) =
      (N : ℝ)*L.val^2*radius Ω x₀^2 := by
    unfold density
    field_simp
    <;> ring
  have heq : fraction Ω N L a T n x₀ =
      T.val*directionalVariance Ω N L a T n / classicalInertia Ω N L a T n x₀ := by
    unfold fraction
    rw [← hid]
    field_simp
  refine ⟨hcl, ?_⟩
  rw [heq]
  apply (le_div_iff₀ hcl).2
  have hd : 0 < size Ω*radius Ω x₀^2 := mul_pos hs (sq_pos_of_pos hR)
  have hfactor : 0 ≤ 2*c₁/(size Ω*radius Ω x₀^2) :=
    div_nonneg (by positivity) hd.le
  have hmul := mul_le_mul_of_nonneg_left hclUpper hfactor
  have hclear : (2*c₁/(size Ω*radius Ω x₀^2))*
      ((N : ℝ)*L.val^2*radius Ω x₀^2/2)*
        (density Ω N L*a^3) ^ (3/8 : ℝ) =
      c₁*(density Ω N L*a^3) ^ (3/8 : ℝ)*(density Ω N L*L.val^5) := by
    rw [← hden]
    field_simp
    <;> ring
  have hpow := Real.rpow_nonneg (mul_nonneg hρ.le (pow_nonneg ha.le 3)) (3/8 : ℝ)
  have hmul'' := mul_le_mul_of_nonneg_right hmul hpow
  rw [hclear] at hmul''
  have hvar := mul_le_mul_of_nonneg_left hmin T.property.le
  nlinarith

theorem finite_volume_assembly (s : Spatial) (Ω : Set R3) (c₀ c₁ : ℝ)
    (hc₁ : 0 < c₁) (hΩ : geometric Ω) (hVolume : VolumeStatement)
    (hRay : CovarianceRayleighStatement) (hIdentity : RotationIdentityStatement)
    (hInertia : ClassicalInertiaStatement) (hArea : UniformAreaStatement s Ω c₀ c₁) :
    UniformNcriStatement s Ω c₀ c₁ := by
  intro a ρ₁ ρ₂ ha hρ₁ hρ₁₂ hsmall
  obtain ⟨L₀, hL₀, hf⟩ := hArea a ρ₁ ρ₂ ha hρ₁ hρ₁₂ hsmall
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL N hd T hT
  obtain ⟨hcfg, hl⟩ := hf L hL N hd T hT
  have hN := density_positive_particle Ω N L (hVolume Ω hΩ).2.2 (hρ₁.trans_le hd.1)
  exact ⟨hcfg, hl, fun n x₀ hn => inertia_fraction_lower hRay hIdentity hInertia
    hVolume Ω N L a T hΩ hN ha hcfg c₁ hc₁ hl n x₀ hn⟩

end SFLean.Full.NCRI
