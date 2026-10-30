module

public import SFLean.Full.Contrib.CC01.Model.Row.Domination
public import SFLean.W.LNX047.FiniteProductResampling
public import SFLean.Proofs.Surgery.B7_Normalize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Surgery

variable {I J P : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [MeasurableSpace P]

def gibbsRow (F : Fiber I J P) (τ : I ≃ J) (i : I) (ω : I → P) : Measure P :=
  (F.K i (τ i)).restrict {w | ∀ k, k ≠ i → (w,ω k) ∈ F.ok i k}

theorem full_slice_eq_gibbsRow (F : Fiber I J P) (hF : FiberLaws F)
    (τ : I ≃ J) (i : I) (ω : I → P) (hω : ω ∈ F.passSet Finset.univ) :
    (F.K i (τ i)).restrict {w | Function.update ω i w ∈ F.passSet Finset.univ} =
      gibbsRow F τ i ω := by
  congr 1
  ext w
  constructor
  · intro hw k hki
    simpa only [Function.update_self, Function.update_of_ne hki] using
      hw i (Finset.mem_univ i) k hki
  · intro hw a _ b hba
    by_cases hai : a = i
    · subst a
      simpa only [Function.update_self, Function.update_of_ne hba] using hw b hba
    · by_cases hbi : b = i
      · subst b
        have h := (hF.2.2.2.2 i a w (ω a)).1 (hw a hai)
        simpa only [Function.update_self, Function.update_of_ne hai] using h
      · simpa only [Function.update_of_ne hai, Function.update_of_ne hbi] using
          hω a (Finset.mem_univ a) b hba

theorem gibbs_weighted_row_resampling (F : Fiber I J P) (hF : FiberLaws F)
    (τ : I ≃ J) (i : I) (g : (I → P) → ℝ≥0∞) (hg : Measurable g)
    (hind : ∀ ω w, g (Function.update ω i w) = g ω)
    (f : P → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, g ω * f (ω i) ∂F.M τ) =
      ∫⁻ ω, g ω * (∫⁻ w, f w ∂SFLean.Full.NCRI.normalize (gibbsRow F τ i ω)) ∂F.M τ := by
  letI (j : I) : IsFiniteMeasure (F.K j (τ j)) := hF.1 j (τ j)
  have hA := B10.measurableSet_passSet F hF Finset.univ
  have hM : F.M τ = (F.pathMeasure τ).restrict (F.passSet Finset.univ) :=
    withDensity_indicator_one hA
  have he := SFLean.Full.W.LNX047.lintegral_restrict_resampling
    (fun j => F.K j (τ j)) (F.passSet Finset.univ) hA i
    (fun ω => g ω * f (ω i)) (hg.mul (hf.comp (measurable_pi_apply i)))
  change (∫⁻ ω, g ω * f (ω i) ∂(F.pathMeasure τ).restrict (F.passSet Finset.univ)) =
    ∫⁻ ω, (∫⁻ w, g (Function.update ω i w) * f (Function.update ω i w i)
      ∂SFLean.Full.NCRI.normalize ((F.K i (τ i)).restrict
        {w | Function.update ω i w ∈ F.passSet Finset.univ}))
      ∂(F.pathMeasure τ).restrict (F.passSet Finset.univ) at he
  rw [← hM] at he
  refine he.trans (lintegral_congr_ae ?_)
  have hpass : ∀ᵐ ω ∂F.M τ, ω ∈ F.passSet Finset.univ := by
    rw [hM]
    exact ae_restrict_mem hA
  filter_upwards [hpass] with ω hω
  rw [full_slice_eq_gibbsRow F hF τ i ω hω]
  simp only [hind, Function.update_self]
  exact lintegral_const_mul _ hf

theorem gibbs_weighted_row_le (F : Fiber I J P) (hF : FiberLaws F)
    (τ : I ≃ J) (i : I) (g : (I → P) → ℝ≥0∞) (hg : Measurable g)
    (hind : ∀ ω w, g (Function.update ω i w) = g ω)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (B : Measure P)
    (hdom : ∀ᵐ ω ∂F.M τ, g ω ≠ 0 →
      c • SFLean.Full.NCRI.normalize (gibbsRow F τ i ω) ≤ B)
    (f : P → ℝ≥0∞) (hf : Measurable f) :
    c * (∫⁻ ω, g ω * f (ω i) ∂F.M τ) ≤
      (∫⁻ ω, g ω ∂F.M τ) * ∫⁻ w, f w ∂B := by
  rw [gibbs_weighted_row_resampling F hF τ i g hg hind f hf,
    ← lintegral_mul_const _ hg, ← lintegral_const_mul' _ _ hc]
  apply lintegral_mono_ae
  filter_upwards [hdom] with ω hω
  by_cases hg0 : g ω = 0
  · simp only [hg0, zero_mul, mul_zero, le_refl]
  · have hi := lintegral_mono' (hω hg0) (le_refl f)
    rw [lintegral_smul_measure, smul_eq_mul] at hi
    calc
      c * (g ω * ∫⁻ w, f w ∂SFLean.Full.NCRI.normalize (gibbsRow F τ i ω)) =
          g ω * (c * ∫⁻ w, f w ∂SFLean.Full.NCRI.normalize (gibbsRow F τ i ω)) := by ac_rfl
      _ ≤ g ω * ∫⁻ w, f w ∂B := mul_le_mul' le_rfl hi

theorem gibbs_mean_weighted_row_le (F : Fiber I J P) (hF : FiberLaws F)
    (i : I) (g : (I ≃ J) → (I → P) → ℝ≥0∞) (hg : ∀ τ, Measurable (g τ))
    (hind : ∀ τ ω w, g τ (Function.update ω i w) = g τ ω)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (B : (I ≃ J) → Measure P)
    (hdom : ∀ τ, ∀ᵐ ω ∂F.M τ, g τ ω ≠ 0 →
      c • SFLean.Full.NCRI.normalize (gibbsRow F τ i ω) ≤ B τ)
    (f : (I ≃ J) → P → ℝ≥0∞) (hf : ∀ τ, Measurable (f τ)) :
    c * F.mean (fun τ ω => g τ ω * f τ (ω i)) ≤
      F.mean (fun τ ω => g τ ω * ∫⁻ w, f τ w ∂B τ) := by
  unfold Fiber.mean Fiber.μE
  simp only [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  rw [mul_left_comm c, Finset.mul_sum]
  apply mul_le_mul' le_rfl
  apply Finset.sum_le_sum
  intro τ _
  have hl : Measurable (fun x : State I J P =>
      g x.matching x.paths * f x.matching (x.paths i)) :=
    measurable_state_test (fun σ ω => g σ ω * f σ (ω i))
      (fun σ => (hg σ).mul ((hf σ).comp (measurable_pi_apply i)))
  have hr : Measurable (fun x : State I J P =>
      g x.matching x.paths * ∫⁻ w, f x.matching w ∂B x.matching) :=
    measurable_state_test (fun σ ω => g σ ω * ∫⁻ w, f σ w ∂B σ)
      (fun σ => (hg σ).mul measurable_const)
  rw [lintegral_map hl (measurable_state_mk τ), lintegral_map hr (measurable_state_mk τ)]
  exact (gibbs_weighted_row_le F hF τ i (g τ) (hg τ) (hind τ) c hc (B τ)
    (hdom τ) (f τ) (hf τ)).trans_eq (lintegral_mul_const _ (hg τ)).symm

end SFLean.Full.Contrib.CC01.Model.Row
