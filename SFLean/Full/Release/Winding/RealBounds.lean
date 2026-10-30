module

public import SFLean.Full.Release.Winding.Package
public import SFLean.Full.Challenge.CorrespondenceConsequences

@[expose] public section

/-! Conversion of finite nonnegative expectations to the real-integral contract. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace SFLean.Full.Release.Winding
open SFLean.Full.Defs.Paths

theorem real_integral_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (C : ℝ)
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hC : 0 ≤ C)
    (hb : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have hi : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ hf0)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all μ hf0)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hb

theorem law_regularity :
    SFLean.Full.Challenge.Correspondence.Winding.LawRegularityStatement := by
  intro N L a β hN ha hA
  have hr := (thm_id_subgaussian N L a β ⟨hN, ha, hA⟩).1
  let := hr.2.2.1
  exact ⟨pos_iff_ne_zero.mpr hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1,
    hr.2.2.2.2, hr.2.2.2.2.integrable (by norm_num)⟩

theorem main_mgf :
    SFLean.Full.Challenge.Correspondence.Winding.ThmMainWindingStatement := by
  intro N L a β hN ha hA t
  have hr := law_regularity N L a β hN ha hA
  exact real_integral_bound (bose N L a β)
    (fun s => Real.exp (inner ℝ t (winding N L s)))
    (Real.exp (β.val * N * ‖t‖ ^ 2 / L.val ^ 2))
    (Real.measurable_exp.comp (measurable_const.inner hr.2.2.2.1))
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
    (thm_main_winding N L a β ⟨hN, ha, hA⟩ t)

theorem scaling_mgf :
    SFLean.Full.Challenge.Correspondence.Winding.CorMainWindingScalingMGFStatement :=
  SFLean.Full.Challenge.Correspondence.scaling_mgf_of_main main_mgf

theorem uniform_radial (a ρ : ℝ) (β : Duration) (hρ : 0 < ρ)
    (N : ℕ → ℕ) (L : ℕ → Length)
    (hstd : ∀ k, SFLean.Full.Winding.Std (N k) (L k) a)
    (hconv : Tendsto (fun k => (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ))
    (p : ℝ) (hp : 1 ≤ p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
    SFLean.Full.Winding.radialMoment (bose (N k) (L k) a β)
      (SFLean.Full.Winding.scaledWinding (N k) (L k)
        (Real.sqrt (β.val * ρ * (L k).val))⁻¹) p ≤ ENNReal.ofReal C := by
  obtain ⟨d, hd, hb⟩ := SFLean.Full.Winding.density_majorant N L ρ hρ hconv
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hΓ : 0 < Real.Gamma (p / 2) := Real.Gamma_pos_of_pos (by positivity)
  refine ⟨(3 : ℝ)^p * p * (4*d)^(p/2) * Real.Gamma (p/2), by positivity, ?_⟩
  intro k
  exact SFLean.Full.Winding.main_scaled_moment thm_id_subgaussian
    SFLean.Full.Winding.generic_radial_moment (N k) (L k) a ρ d p β
    (hstd k) hρ hd (hb k) hp

theorem scaling_moments :
    SFLean.Full.Challenge.Correspondence.Winding.CorMainWindingScalingMomentsStatement := by
  intro a ρ β ha hρ N L hN hA hconv p hp
  obtain ⟨C, hC, hb⟩ := uniform_radial a ρ β hρ N L
    (fun k => ⟨hN k, ha, hA k⟩) hconv p hp
  refine ⟨C, hC, ?_⟩
  intro k
  have hW := (law_regularity (N k) (L k) a β (hN k) ha (hA k)).2.2.2.1
  have hscaled := SFLean.Full.Winding.scaled_measurable (N k) (L k)
    (Real.sqrt (β.val * ρ * (L k).val))⁻¹ hW
  exact real_integral_bound (bose (N k) (L k) a β)
    (fun s => ‖SFLean.Full.Winding.scaledWinding (N k) (L k)
      (Real.sqrt (β.val * ρ * (L k).val))⁻¹ s‖ ^ p) C
    (by fun_prop) (fun _ => Real.rpow_nonneg (norm_nonneg _) _) hC (hb k)

end SFLean.Full.Release.Winding
