module

public import SFLean.Full.NCRI.AllAxes

@[expose] public section

/-! Proved passage from the closed finite-volume endpoint to the strict limiting endpoint. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

theorem lowerLimit_of_lower_bound {u v : ℕ → ℝ} {c : ℝ}
    (hv : Tendsto v atTop (𝓝 c)) (hvu : ∀ᶠ k in atTop, v k ≤ u k) : lowerLimit u c := by
  intro c' hc'
  filter_upwards [hv.eventually_const_lt hc', hvu] with k hk hku
  exact hk.trans_le hku

theorem normalizedArea_density_ratio (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (r ρ : ℝ) (hr : 0 < r) (hρ : 0 < ρ) :
    normalizedArea Ω N L a T ρ = (r/ρ)*normalizedArea Ω N L a T r := by
  unfold normalizedArea
  field_simp

theorem temperatureStar_limit (s : Spatial) {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hα : 0 < s.alpha0) (T : Temperature) (hT : T.val < temperatureStar s a ρ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 ρ)) :
    Tendsto (fun k => temperatureStar s a (r k)) atTop (𝓝 (temperatureStar s a ρ)) := by
  have hbase : 0 < ρ*a^3 := mul_pos hρ (pow_pos ha 3)
  have hD : 0 < referenceDensity s a ρ := by unfold referenceDensity; positivity
  have hlog : Real.log (referenceDensity s a ρ) ≠ 0 := by
    intro hz
    have : T.val < 0 := by simpa [temperatureStar, hz] using hT
    exact (lt_trans T.property this).false
  have hd : Tendsto (fun k => referenceDensity s a (r k)) atTop
      (𝓝 (referenceDensity s a ρ)) := by
    exact ((hr.mul_const (a^3)).rpow_const (Or.inl hbase.ne')).const_mul _
  exact ((hr.mul_const a).div
    (((Real.continuousAt_log hD.ne').tendsto.comp hd).const_mul 16)
      (mul_ne_zero (by norm_num) hlog))

theorem thermodynamic_assembly (s : Spatial) (Ω : Set R3) (c₀ c₁ : ℝ)
    (hα : 0 < s.alpha0) (hU : UniformNcriStatement s Ω c₀ c₁) :
    MainAtStatement s Ω c₀ c₁ := by
  intro a ρ ha hρ hsmall T hT N L hseq
  obtain ⟨L₀, hL₀, hf⟩ := hU a (ρ/2) (2*ρ) ha (by positivity) (by linarith)
    (by nlinarith)
  have hd : ∀ᶠ k in atTop, density Ω (N k) (L k) ∈ Icc (ρ/2) (2*ρ) :=
    hseq.2.2.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have ht : ∀ᶠ k in atTop, T.val ≤ temperatureStar s a (density Ω (N k) (L k)) :=
    ((temperatureStar_limit s ha hρ hα T hT hseq.2.2).eventually_const_lt hT).mono
      (fun _ hk => hk.le)
  have he : ∀ᶠ k in atTop,
      (configuration Ω (N k) (L k) a).Nonempty ∧
      c₁*(density Ω (N k) (L k)*a^3) ^ (3/8 : ℝ) ≤
        normalizedArea Ω (N k) (L k) a T (density Ω (N k) (L k)) ∧
      ∀ n x₀ : R3, ‖n‖ = 1 → 0 < classicalInertia Ω (N k) (L k) a T n x₀ ∧
        (2*c₁/(size Ω*radius Ω x₀^2))*(density Ω (N k) (L k)*a^3) ^ (3/8 : ℝ) ≤
          fraction Ω (N k) (L k) a T n x₀ := by
    filter_upwards [hseq.2.1.eventually_ge_atTop L₀, hd, ht] with k hL hdk htk
    exact hf (L k) hL (N k) hdk T htk
  have hp : Tendsto (fun k => (density Ω (N k) (L k)*a^3) ^ (3/8 : ℝ))
      atTop (𝓝 ((ρ*a^3) ^ (3/8 : ℝ))) :=
    (hseq.2.2.mul_const (a^3)).rpow_const (Or.inl (by positivity))
  have hga : Tendsto (fun k => (density Ω (N k) (L k)/ρ)*
      (c₁*(density Ω (N k) (L k)*a^3) ^ (3/8 : ℝ)))
      atTop (𝓝 (c₁*(ρ*a^3) ^ (3/8 : ℝ))) := by
    simpa [div_self hρ.ne'] using (hseq.2.2.div_const ρ).mul (hp.const_mul c₁)
  have hlea : ∀ᶠ k in atTop,
      (density Ω (N k) (L k)/ρ)*(c₁*(density Ω (N k) (L k)*a^3) ^ (3/8 : ℝ)) ≤
        normalizedArea Ω (N k) (L k) a T ρ := by
    filter_upwards [he, hd] with k hk hdk
    have hr : 0 < density Ω (N k) (L k) := lt_of_lt_of_le (by positivity) hdk.1
    rw [normalizedArea_density_ratio Ω (N k) (L k) a T _ ρ hr hρ]
    exact mul_le_mul_of_nonneg_left hk.2.1 (div_nonneg hr.le hρ.le)
  refine ⟨lowerLimit_of_lower_bound hga hlea, ?_⟩
  intro n x₀ hn
  exact lowerLimit_of_lower_bound
    (hp.const_mul (2*c₁/(size Ω*radius Ω x₀^2)))
    (he.mono (fun _ hk => (hk.2.2 n x₀ hn).2))

theorem headline_of_coordinate_family (s : Spatial) (hα : 0 < s.alpha0)
    (hVolume : VolumeStatement) (hRay : CovarianceRayleighStatement)
    (hRotate : DirectionalRotationStatement) (hAlign : AlignDirectionStatement)
    (hIdentity : RotationIdentityStatement) (hInertia : ClassicalInertiaStatement)
    (hCoordinate : ∀ Ω : Set R3, geometric Ω → ∃ c₀ : ℝ, 0 < c₀ ∧
      ∃ c₁ : ℝ, 0 < c₁ ∧ CoordinateWindowStatement s Ω c₀ c₁) :
    ThmMainNcriStatement s := by
  intro Ω hΩ
  obtain ⟨c₀, hc₀, c₁, hc₁, hC⟩ := hCoordinate Ω hΩ
  have hA := all_axes_uniform s Ω c₀ c₁ hΩ hVolume hRay hRotate hAlign hC
  have hU := finite_volume_assembly s Ω c₀ c₁ hc₁ hΩ hVolume hRay hIdentity hInertia hA
  exact ⟨c₀, hc₀, c₁, hc₁, hU, thermodynamic_assembly s Ω c₀ c₁ hα hU⟩

end SFLean.Full.NCRI
