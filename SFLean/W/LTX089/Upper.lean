module

public import SFLean.Full.Torus.UpstreamContracts
public import SFLean.Full.Challenge.CorrespondenceSCStiffnessPaths
public import SFLean.Full.Winding.ScalingEasy

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.LTX089

open SFLean.Full.Defs.Paths

theorem nonnegative_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x, 0 ≤ f x) (hm : AEStronglyMeasurable f μ)
    (hb : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have hnonneg := ae_of_all μ hf
  have hint : Integrable f μ := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hm]
  exact ENNReal.toReal_le_of_le_ofReal hC hb

theorem scaled_winding_eq (N : ℕ) (L : Length)
    (T : SFLean.Full.Operators.Temperature) (ρ : ℝ) :
    SFLean.Full.Challenge.Stiffness.scaledWinding N L T ρ =
      SFLean.Full.Winding.scaledWinding N L (Real.sqrt (T.val⁻¹ * ρ * L.val))⁻¹ := rfl

theorem PublicUpperBridgeStatement_holds :
    SFLean.Full.Torus.PublicUpperBridgeStatement := by
  intro hmain _htails
  constructor
  · intro a ρ ha hρ T N L hN hallowed u
    have hstd : SFLean.Full.Winding.Std N L a := ⟨hN, ha, hallowed⟩
    let β := SFLean.Full.Challenge.Stiffness.betaOf T
    have hmeas := (hmain N L a β hstd).1.2.2.2.1
    have hscaled := SFLean.Full.Winding.scaled_measurable N L
      (Real.sqrt (β.val * ρ * L.val))⁻¹ hmeas
    have hb := SFLean.Full.Winding.main_scaled_mgf
      (SFLean.Full.Winding.assemble_main_winding hmain) N L a ρ β hstd hρ u
    rw [scaled_winding_eq]
    apply nonnegative_integral_bound
    · exact (Real.exp_pos _).le
    · intro x
      exact (Real.exp_pos _).le
    · exact ((measurable_const.inner hscaled).exp).aestronglyMeasurable
    · exact hb
  · intro a ρ ha hρ T N L hN hallowed hconv p hp
    have hstd (k : ℕ) : SFLean.Full.Winding.Std (N k) (L k) a :=
      ⟨hN k, ha, hallowed k⟩
    obtain ⟨d, hd, hdens⟩ := SFLean.Full.Winding.density_majorant N L ρ hρ hconv
    let C : ℝ := (3 : ℝ)^p * p * (4*d)^(p/2) * Real.Gamma (p/2)
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have hC : 0 ≤ C := by
      dsimp [C]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hp0.le)
        (Real.rpow_nonneg (by positivity) _))
        (Real.Gamma_pos_of_pos (by positivity)).le
    refine ⟨C, hC, ?_⟩
    intro k
    let β := SFLean.Full.Challenge.Stiffness.betaOf T
    have hmeas := (hmain (N k) (L k) a β (hstd k)).1.2.2.2.1
    have hscaled := SFLean.Full.Winding.scaled_measurable (N k) (L k)
      (Real.sqrt (β.val * ρ * (L k).val))⁻¹ hmeas
    have hb := SFLean.Full.Winding.main_scaled_moment hmain
      SFLean.Full.Winding.generic_radial_moment (N k) (L k) a ρ d p β
      (hstd k) hρ hd (hdens k) hp
    rw [scaled_winding_eq]
    apply nonnegative_integral_bound _ _ C hC
    · intro x
      exact Real.rpow_nonneg (norm_nonneg _) _
    · exact (hscaled.norm.pow_const p).aestronglyMeasurable
    · exact hb

end SFLean.Full.W.LTX089
