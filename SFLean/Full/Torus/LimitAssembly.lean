module

public import SFLean.Full.Torus.PhysicalAssembly

@[expose] public section

/-! Thermodynamic passage and actual normalized winding limits, P:4028–4054. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

def NormalizedVarianceIdentityStatement : Prop :=
  ∀ (N : ℕ) (L a T ρ : ℝ), 0 < N → 0 < L → 0 < a → 0 < T → 0 < ρ →
    configurationNonempty N L a → ∀ u : R3,
      ProbabilityTheory.variance (fun x : R3 => inner ℝ u x) (normalizedLaw N L a T ρ) =
        2*(density N L/ρ)*response N L a T*‖u‖^2
def NormalizedVarianceBridgeStatement : Prop :=
  PollockCeperleyStatement → SFLean.Full.Winding.ThmIdSubgaussianStatement →
    NormalizedVarianceIdentityStatement
def WeakVarianceTransferConclusion : Prop :=
  ∀ (a T ρ : ℝ), 0 < a → 0 < T → 0 < ρ →
  ∀ (N : ℕ → ℕ) (L : ℕ → ℝ), Thermodynamic N L ρ →
    (∀ᶠ k in atTop, 0 < N k ∧ 0 < L k ∧ configurationNonempty (N k) (L k) a) →
    ∀ (φ : ℕ → ℕ) (ν : Measure R3), StrictMono φ → IsProbabilityMeasure ν →
      SFLean.Full.Winding.weaklyConverges
        (fun k => normalizedLaw (N (φ k)) (L (φ k)) a T ρ) ν →
      ∀ u : R3, MemLp (fun x : R3 => inner ℝ u x) 2 ν ∧
        Tendsto (fun k => ProbabilityTheory.variance (fun x : R3 => inner ℝ u x)
          (normalizedLaw (N (φ k)) (L (φ k)) a T ρ)) atTop
          (𝓝 (ProbabilityTheory.variance (fun x : R3 => inner ℝ u x) ν))
def WeakVarianceTransferStatement : Prop :=
  SFLean.Full.Winding.UniversalScalingUpperStatement →
    SFLean.Full.Winding.ThmIdSubgaussianStatement → WeakVarianceTransferConclusion

theorem thermodynamic_density {N : ℕ → ℕ} {L : ℕ → ℝ} {ρ : ℝ}
    (h : Thermodynamic N L ρ) : Tendsto (fun k => density (N k) (L k)) atTop (𝓝 ρ) := by
  simpa only [density,SFLean.Skeleton.density,SFLean.Skeleton.Domain.unitSize,mul_one] using h.2.2

theorem assemble_eventual (α0 c₀ c₁ : ℝ) (hα0 : 2 ≤ α0) (hu : UniformHolds α0 c₀ c₁) :
    EventualHolds α0 c₀ c₁ := by
  intro a ρ ha hρ hsmall T hT hTstar N L hseq
  have hhalf : 0 < ρ/2 := by linarith
  have hinterval : ρ/2 ≤ 2*ρ := by linarith
  have hsmall' : (2*ρ)*a^3 ≤ 2*c₀ := by nlinarith
  obtain ⟨L0,hL0,hbound⟩ := hu a (ρ/2) (2*ρ) ha hhalf hinterval hsmall'
  have eL : ∀ᶠ k in atTop, L0 ≤ L k := hseq.2.1.eventually_ge_atTop L0
  have eN : ∀ᶠ k in atTop, 0 < (N k : ℝ) := hseq.1.eventually (eventually_gt_atTop 0)
  have eρ : ∀ᶠ k in atTop, density (N k) (L k) ∈ Ioo (ρ/2) (2*ρ) :=
    (thermodynamic_density hseq).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hcont := SFLean.Skeleton.q2b_tstar_continuous_at α0 a ρ (by linarith) ha hρ (hT.trans hTstar)
  have eT : ∀ᶠ k in atTop, T < Tstar α0 a (density (N k) (L k)) :=
    (hcont.tendsto.comp (thermodynamic_density hseq)).eventually_const_lt hTstar
  filter_upwards [eL,eN,eρ,eT] with k hL hN hden htemp
  exact ⟨hL0.trans_le hL,Nat.cast_pos.mp hN,
    hbound (L k) hL (N k) ⟨hden.1.le,hden.2.le⟩ T hT htemp.le⟩

theorem assemble_main (hpc : PollockCeperleyStatement) (α0 c₀ c₁ : ℝ)
    (he : EventualHolds α0 c₀ c₁) : MainHolds α0 c₀ c₁ := by
  intro a ρ ha hρ hsmall T hT hTstar N L hseq
  have hev := he a ρ ha hρ hsmall T hT hTstar N L hseq
  have hg : Tendsto (fun k => c₁*(density (N k) (L k)*a^3)^(3/8 : ℝ)) atTop
      (𝓝 (c₁*(ρ*a^3)^(3/8 : ℝ))) :=
    tendsto_const_nhds.mul (((thermodynamic_density hseq).mul_const (a^3)).rpow_const
      (Or.inl (ne_of_gt (mul_pos hρ (pow_pos ha 3)))))
  have hle : ∀ᶠ k in atTop, c₁*(density (N k) (L k)*a^3)^(3/8 : ℝ) ≤ response (N k) (L k) a T :=
    hev.mono fun _ hk => hk.2.2.2
  have hub : ∀ᶠ k in atTop, response (N k) (L k) a T ≤ 1 :=
    hev.mono fun k hk => (hpc (N k) (L k) a T hk.2.1 hk.1 ha hT hk.2.2.1 hk.1 hT).2.2.2.2
  exact SFLean.Skeleton.node_liminf_comparison _ _ _ 1 hg hle hub

theorem assemble_covariance_lower (hnorm : NormalizedVarianceIdentityStatement)
    (hweak : WeakVarianceTransferConclusion) (α0 c₀ c₁ : ℝ)
    (he : EventualHolds α0 c₀ c₁) : LowerCovarianceHolds α0 c₀ c₁ := by
  intro a ρ ha hρ hsmall T hT hwindow N L hseq φ ν hφ hν hconv u
  have hev := he a ρ ha hρ hsmall T hT hwindow N L hseq
  have hfinite := hweak a T ρ ha hT hρ N L hseq
    (hev.mono fun _ hk => ⟨hk.2.1,hk.1,hk.2.2.1⟩) φ ν hφ hν hconv u
  have hden : Tendsto (fun k => density (N (φ k)) (L (φ k))) atTop (𝓝 ρ) :=
    (thermodynamic_density hseq).comp hφ.tendsto_atTop
  have hratio : Tendsto (fun k => density (N (φ k)) (L (φ k))/ρ) atTop (𝓝 1) := by
    simpa only [div_self hρ.ne'] using hden.div_const ρ
  have hpower := (hden.mul_const (a^3)).rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 3/8))
  have hlower : Tendsto
      (fun k => 2*(density (N (φ k)) (L (φ k))/ρ)*
        (c₁*(density (N (φ k)) (L (φ k))*a^3)^(3/8 : ℝ))*‖u‖^2) atTop
      (𝓝 (2*c₁*(ρ*a^3)^(3/8 : ℝ)*‖u‖^2)) := by
    simpa only [mul_one,mul_assoc] using ((hratio.const_mul 2).mul (hpower.const_mul c₁)).mul_const (‖u‖^2)
  refine ⟨hfinite.1,le_of_tendsto_of_tendsto hlower hfinite.2 ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually hev] with k hk
  rw [hnorm (N (φ k)) (L (φ k)) a T ρ hk.2.1 hk.1 ha hT hρ hk.2.2.1]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg ‖u‖)
  apply mul_le_mul_of_nonneg_left hk.2.2.2
  exact mul_nonneg (by norm_num) (div_nonneg
    (div_nonneg (Nat.cast_nonneg _) (pow_pos hk.1 3).le) hρ.le)

/-- The final theorem has exactly one physical supply input after its named proof nodes. -/
theorem assemble_headlines (sc : SFLean.Skeleton.Spatial) (hsc : sc.Basic)
    (hparameters : ParameterSelectionStatement sc) (hscaled : ScaledTheoremStatement)
    (hcfg : ScaledNonemptyStatement) (hdilation : DilationStatement)
    (hpc : PollockCeperleyStatement) (hnorm : NormalizedVarianceIdentityStatement)
    (hweak : WeakVarianceTransferConclusion) : HeadlineStatement sc := by
  intro hsupply
  obtain ⟨c,hcsc,hc⟩ := hparameters hsupply
  obtain ⟨hc0,hc1⟩ := choice_constants_positive c hc.1
  have hu := assemble_uniform hscaled hcfg hdilation c hc
  rw [hcsc] at hu
  have he := assemble_eventual sc.α0 (c0 c) (c1 c) hsc.1 hu
  have hgap := choice_dilution_gap c hc.1
  rw [hcsc] at hgap
  exact ⟨c0 c,hc0,c1 c,hc1,hgap,hu,he,assemble_main hpc _ _ _ he,
    assemble_covariance_lower hnorm hweak _ _ _ he⟩

end SFLean.Full.Torus
