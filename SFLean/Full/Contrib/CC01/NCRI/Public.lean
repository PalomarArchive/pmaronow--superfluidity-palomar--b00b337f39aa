module

public import SFLean.Full.NCRI.Limits
public import SFLean.Full.NCRI.GeometryEasy
public import SFLean.Full.Challenge.V2.GeometryRotation
public import SFLean.Full.Challenge.V2.CorrespondenceSCNCRIPaths
public import SFLean.Full.Challenge.V2.CorrespondenceSCNCRIOperators

@[expose] public section

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.NCRI
open SFLean.Full.NCRI

def spatial (s : SFLean.Full.Challenge.V2.NCRI.SpatialData) : Spatial :=
  ⟨s.alpha0, s.ell, s.theta, s.b, s.Creg⟩

theorem size_eq (Ω : Set R3) :
    size Ω = SFLean.Full.Challenge.V2.NCRI.shapeVolume Ω := rfl

theorem density_eq (Ω : Set R3) (N : ℕ) (L : Length) :
    density Ω N L = (N : ℝ) /
      (L.val^3 * SFLean.Full.Challenge.V2.NCRI.shapeVolume Ω) := rfl

theorem radius_eq (Ω : Set R3) (x : R3) :
    radius Ω x = SFLean.Full.Challenge.V2.NCRI.shapeRadius Ω x := by
  unfold radius SFLean.Full.Challenge.V2.NCRI.shapeRadius
  congr 1
  ext r
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

theorem normalized_eq (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (ρ : ℝ) :
    normalizedArea Ω N L a T ρ =
      SFLean.Full.Challenge.V2.NCRI.leastAreaCovariance N Ω L a T /
        (T.val⁻¹ * ρ * L.val^5) := by
  change T.val * leastArea Ω N L a T / (ρ * L.val^5) =
    leastArea Ω N L a T / (T.val⁻¹ * ρ * L.val^5)
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem fraction_eq (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (n x : R3) (h : 0 < classicalInertia Ω N L a T n x) :
    fraction Ω N L a T n x =
      SFLean.Full.Challenge.V2.NCRI.Operators.ncriFraction N Ω L a T n x := by
  change (1 - inertia Ω N L a T n x / classicalInertia Ω N L a T n x) =
    if 0 < classicalInertia Ω N L a T n x then
      1 - inertia Ω N L a T n x / classicalInertia Ω N L a T n x else 0
  rw [if_pos h]

/-- Only the scalar deficit identity is needed to turn area into a fraction. -/
def ScalarDeficitStatement : Prop :=
  ∀ (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    ∀ n x : R3, ‖n‖ = 1 →
      classicalInertia Ω N L a T n x - inertia Ω N L a T n x =
        T.val * directionalVariance Ω N L a T n

/-- Positivity and differentiability refer to the actual rotating spectrum. -/
def RotatingRegularityStatement : Prop :=
  ∀ (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    ∀ n x : R3, ‖n‖ = 1 →
      (∀ ω, 0 < SFLean.Full.Operators.containerPartition N
        (SFLean.Full.Operators.dilate L Ω) a T n (L.val • x) ω ∧
        SFLean.Full.Operators.containerPartition N
          (SFLean.Full.Operators.dilate L Ω) a T n (L.val • x) ω ≠ ⊤) ∧
      ContDiff ℝ 2 (SFLean.Full.Operators.physicalRotatingFreeEnergy N Ω L a T n x)

/-- The coarse area interface is refined to local leaves in AreaClosure. -/
def AreaFamilyStatement : Prop :=
  ∀ s : SFLean.Full.Challenge.V2.NCRI.SpatialData,
    SFLean.Full.Challenge.V2.NCRI.NumericalLocalConditions s →
    SFLean.Full.Challenge.V2.NCRI.ContainerJointSupply s →
    ∀ Ω : Set R3, geometric Ω → ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      UniformAreaStatement (spatial s) Ω c₀ c₁

theorem geometry_meaning (hRadius : RadiusStatement) (Ω : Set R3) (hΩ : geometric Ω) :
    SFLean.Full.Challenge.V2.NCRI.GeometryMeaning Ω := by
  obtain ⟨_, hfinite, hvol⟩ := container_volume Ω hΩ
  have hpos : 0 < SFLean.Full.Challenge.V2.NCRI.shapeMass Ω :=
    ENNReal.toReal_pos_iff.mp hvol |>.1
  refine ⟨hpos, hfinite, hvol,
    SFLean.Full.Challenge.V2.GeometryCorrespondence.bulk_cutoff_exists Ω hΩ.1 hΩ.2.1 hΩ.2.2,
    fun x => ?_⟩
  rw [← radius_eq]
  exact (hRadius Ω hΩ x).1

theorem container_meaning (hNorm : NormalizerStatement) (hL2 : ContainerAreaL2Statement)
    (hInertia : ClassicalInertiaStatement) (hRegular : RotatingRegularityStatement)
    (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature)
    (hΩ : geometric Ω) (hN : 1 ≤ N) (ha : 0 < a)
    (hcfg : (configuration Ω N L a).Nonempty) :
    SFLean.Full.Challenge.V2.NCRI.ContainerMeaning N Ω L a T := by
  obtain ⟨hzero, hfinite, hprob⟩ := hNorm Ω L a N T hΩ hN ha hcfg
  refine ⟨hN, hcfg, pos_iff_ne_zero.mpr hzero, hfinite, hprob,
    (hL2 Ω N L a T hΩ hN ha hcfg).2, ?_⟩
  intro n hn x
  obtain ⟨_, hc, _⟩ := hInertia Ω N L a T hΩ hN ha hcfg n x hn
  exact ⟨hc, (hRegular Ω N L a T hΩ hN ha hcfg n x hn).1,
    (hRegular Ω N L a T hΩ hN ha hcfg n x hn).2⟩

theorem scalar_fraction_lower (hRay : CovarianceRayleighStatement)
    (hDeficit : ScalarDeficitStatement) (hInertia : ClassicalInertiaStatement)
    (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature)
    (hΩ : geometric Ω) (hN : 1 ≤ N) (ha : 0 < a)
    (hcfg : (configuration Ω N L a).Nonempty) (c : ℝ) (hc : 0 < c)
    (hl : c * (density Ω N L * a^3) ^ (3/8 : ℝ) ≤
      normalizedArea Ω N L a T (density Ω N L))
    (n x : R3) (hn : ‖n‖ = 1) :
    (2*c/(size Ω * radius Ω x^2)) * (density Ω N L * a^3) ^ (3/8 : ℝ) ≤
      SFLean.Full.Challenge.V2.NCRI.Operators.ncriFraction N Ω L a T n x := by
  have hs := (container_volume Ω hΩ).2.2
  have hnr : (0 : ℝ) < N := by exact_mod_cast hN
  have hρ : 0 < density Ω N L := div_pos hnr (mul_pos (pow_pos L.property 3) hs)
  obtain ⟨hR, hcl, hupper⟩ := hInertia Ω N L a T hΩ hN ha hcfg n x hn
  have hid := hDeficit Ω N L a T hΩ hN ha hcfg n x hn
  have hmin := leastArea_le hRay Ω N L a T hΩ hN ha hcfg n hn
  have hbase : c * (density Ω N L * a^3) ^ (3/8 : ℝ) *
      (density Ω N L * L.val^5) ≤ T.val * leastArea Ω N L a T :=
    (le_div_iff₀ (mul_pos hρ (pow_pos L.property 5))).mp hl
  have hden : density Ω N L * L.val^5 * (size Ω * radius Ω x^2) =
      (N : ℝ) * L.val^2 * radius Ω x^2 := by
    unfold density
    field_simp
    <;> ring
  have heq : fraction Ω N L a T n x =
      T.val * directionalVariance Ω N L a T n / classicalInertia Ω N L a T n x := by
    unfold fraction
    rw [← hid]
    field_simp
  rw [← fraction_eq Ω N L a T n x hcl, heq]
  apply (le_div_iff₀ hcl).2
  have hd : 0 < size Ω * radius Ω x^2 := mul_pos hs (sq_pos_of_pos hR)
  have hm := mul_le_mul_of_nonneg_left hupper
    (show 0 ≤ 2*c/(size Ω * radius Ω x^2) by positivity)
  have hclear : (2*c/(size Ω * radius Ω x^2)) *
      ((N : ℝ) * L.val^2 * radius Ω x^2/2) * (density Ω N L * a^3) ^ (3/8 : ℝ) =
      c * (density Ω N L * a^3) ^ (3/8 : ℝ) * (density Ω N L * L.val^5) := by
    rw [← hden]
    field_simp
    <;> ring
  have hm' := mul_le_mul_of_nonneg_right hm
    (Real.rpow_nonneg (mul_nonneg hρ.le (pow_nonneg ha.le 3)) (3/8 : ℝ))
  rw [hclear] at hm'
  have hv := mul_le_mul_of_nonneg_left hmin T.property.le
  linarith

theorem uniform_of_area (hNorm : NormalizerStatement) (hL2 : ContainerAreaL2Statement)
    (hInertia : ClassicalInertiaStatement) (hRegular : RotatingRegularityStatement)
    (hRay : CovarianceRayleighStatement) (hDeficit : ScalarDeficitStatement)
    (s : SFLean.Full.Challenge.V2.NCRI.SpatialData) (Ω : Set R3) (hΩ : geometric Ω)
    (c₀ c₁ : ℝ) (hc₁ : 0 < c₁) (hArea : UniformAreaStatement (spatial s) Ω c₀ c₁) :
    SFLean.Full.Challenge.V2.NCRI.NCRIUniformStatement s.alpha0 c₀ c₁ Ω := by
  intro a ρ₁ ρ₂ ha hρ₁ hρ₁₂ hsmall
  obtain ⟨L₀, hL₀, hf⟩ := hArea a ρ₁ ρ₂ ha hρ₁ hρ₁₂ hsmall
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL N hN
  dsimp only
  intro hdlo hdhi T hT
  obtain ⟨hcfg, hl⟩ := hf L hL N ⟨hdlo, hdhi⟩ T hT
  refine ⟨container_meaning hNorm hL2 hInertia hRegular Ω N L a T hΩ hN ha hcfg,
    ?_, ?_⟩
  · simpa only [normalized_eq, density_eq] using hl
  · intro n hn x
    simpa only [radius_eq, size_eq, density_eq] using
      scalar_fraction_lower hRay hDeficit hInertia Ω N L a T hΩ hN ha hcfg c₁ hc₁ hl n x hn

theorem asymptotic_of_uniform (s : SFLean.Full.Challenge.V2.NCRI.SpatialData)
    (hα : 0 < s.alpha0) (Ω : Set R3) (c₀ c₁ : ℝ)
    (hU : SFLean.Full.Challenge.V2.NCRI.NCRIUniformStatement s.alpha0 c₀ c₁ Ω) :
    SFLean.Full.Challenge.V2.NCRI.NCRIAsymptoticStatement s.alpha0 c₀ c₁ Ω := by
  intro a ρ ha hρ hsmall T hT N L hN hNt hLt hρt
  obtain ⟨L₀, hL₀, hf⟩ := hU a (ρ/2) (2*ρ) ha (by positivity) (by linarith)
    (by nlinarith)
  have hd : ∀ᶠ k in atTop, density Ω (N k) (L k) ∈ Icc (ρ/2) (2*ρ) :=
    hρt.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have ht : ∀ᶠ k in atTop, T.val ≤ temperatureStar (spatial s) a (density Ω (N k) (L k)) :=
    ((temperatureStar_limit (spatial s) ha hρ hα T hT hρt).eventually_const_lt hT).mono
      (fun _ hk => hk.le)
  have he : ∀ᶠ k in atTop,
      SFLean.Full.Challenge.V2.NCRI.ContainerMeaning (N k) Ω (L k) a T ∧
      c₁ * (density Ω (N k) (L k) * a^3) ^ (3/8 : ℝ) ≤
        normalizedArea Ω (N k) (L k) a T (density Ω (N k) (L k)) ∧
      ∀ n : R3, ‖n‖ = 1 → ∀ x : R3,
        (2*c₁/(size Ω * radius Ω x^2)) * (density Ω (N k) (L k) * a^3) ^ (3/8 : ℝ) ≤
          SFLean.Full.Challenge.V2.NCRI.Operators.ncriFraction (N k) Ω (L k) a T n x := by
    filter_upwards [hLt.eventually_ge_atTop L₀, hd, ht] with k hL hdk htk
    simpa only [← normalized_eq, ← radius_eq, ← size_eq, density] using
      hf (L k) hL (N k) (hN k) hdk.1 hdk.2 T htk
  have hp : Tendsto (fun k => (density Ω (N k) (L k) * a^3) ^ (3/8 : ℝ))
      atTop (𝓝 ((ρ*a^3) ^ (3/8 : ℝ))) :=
    (hρt.mul_const (a^3)).rpow_const (Or.inl (by positivity))
  have hga : Tendsto (fun k => (density Ω (N k) (L k)/ρ) *
      (c₁ * (density Ω (N k) (L k) * a^3) ^ (3/8 : ℝ)))
      atTop (𝓝 (c₁ * (ρ*a^3) ^ (3/8 : ℝ))) := by
    simpa only [← density_eq, div_self hρ.ne', one_mul] using
      (hρt.div_const ρ).mul (hp.const_mul c₁)
  have hlea : ∀ᶠ k in atTop,
      (density Ω (N k) (L k)/ρ) * (c₁ * (density Ω (N k) (L k) * a^3) ^ (3/8 : ℝ)) ≤
        normalizedArea Ω (N k) (L k) a T ρ := by
    filter_upwards [he, hd] with k hk hdk
    have hr : 0 < density Ω (N k) (L k) := lt_of_lt_of_le (by positivity) hdk.1
    rw [normalizedArea_density_ratio Ω (N k) (L k) a T _ ρ hr hρ]
    exact mul_le_mul_of_nonneg_left hk.2.1 (div_nonneg hr.le hρ.le)
  refine ⟨he.mono (fun _ hk => hk.1), ?_, ?_⟩
  · change lowerLimit _ _
    simpa only [normalized_eq] using lowerLimit_of_lower_bound hga hlea
  · intro n hn x
    rw [← radius_eq, ← size_eq]
    exact lowerLimit_of_lower_bound (hp.const_mul (2*c₁/(size Ω * radius Ω x^2)))
      (he.mono (fun _ hk => hk.2.2 n hn x))

theorem ncri_challenge_of_area (hArea : AreaFamilyStatement)
    (hNorm : NormalizerStatement) (hL2 : ContainerAreaL2Statement)
    (hRadius : RadiusStatement) (hInertia : ClassicalInertiaStatement)
    (hRegular : RotatingRegularityStatement) (hRay : CovarianceRayleighStatement)
    (hDeficit : ScalarDeficitStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement := by
  intro s hs hSupply Ω hopen hne hbounded
  have hΩ : geometric Ω := ⟨hopen, hbounded, hne⟩
  have hα : 0 < s.alpha0 := by
    have htwo : 2 ≤ s.alpha0 := hs.1
    linarith
  obtain ⟨d₀, c₁, hd₀, hc₁, hA⟩ := hArea s hs hSupply Ω hΩ
  let c₀ := min d₀ (s.alpha0^3/4)
  have hc₀ : 0 < c₀ := lt_min hd₀ (by positivity)
  have hgap : 2*c₀ < s.alpha0^3 := by
    have := min_le_right d₀ (s.alpha0^3/4)
    dsimp [c₀]
    nlinarith [pow_pos hα 3]
  have hA' : UniformAreaStatement (spatial s) Ω c₀ c₁ := by
    intro a ρ₁ ρ₂ ha hρ₁ hρ₁₂ hsmall
    exact hA a ρ₁ ρ₂ ha hρ₁ hρ₁₂
      (hsmall.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)))
  have hU := uniform_of_area hNorm hL2 hInertia hRegular hRay hDeficit s Ω hΩ c₀ c₁ hc₁ hA'
  exact ⟨geometry_meaning hRadius Ω hΩ, c₀, c₁, hc₀, hc₁, hgap,
    asymptotic_of_uniform s hα Ω c₀ c₁ hU, hU⟩

end SFLean.Full.Contrib.CC01.NCRI
