module

public import SFLean.Full.Winding.Easy
public import SFLean.Proofs.Normal.ScalingUpper

@[expose] public section

/-! Closed scaling algebra and moment bounds, reusing L4's Euclidean norm estimate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace SFLean.Full.Winding
open SFLean.Full.Defs.Paths

theorem scaled_measurable (N : ℕ) (L : Length) (r : ℝ) (hW : Measurable (winding N L)) :
    Measurable (scaledWinding N L r) := by
  unfold scaledWinding
  exact (measurable_const : Measurable (fun _ : Sample N L => r)).smul hW

theorem laplace_smul {α : Type*} [MeasurableSpace α] (μ : Measure α) (X : α → R3)
    (r : ℝ) (t : R3) : laplace μ (fun s => r • X s) t = laplace μ X (r • t) := by
  apply lintegral_congr
  intro s
  rw [real_inner_smul_right, real_inner_smul_left]

theorem laplace_scaledLaw (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (r : ℝ)
    (hW : Measurable (winding N L)) (t : R3) :
    laplace (scaledLaw N L a β r) id t = laplace (bose N L a β) (scaledWinding N L r) t := by
  unfold laplace scaledLaw
  rw [lintegral_map (by fun_prop) (scaled_measurable N L r hW)]
  rfl

theorem main_scaled_mgf : MainScaledMGFStatement := by
  intro hmain N L a ρ β hstd hρ t
  have hq : 0 < β.val * ρ * L.val := mul_pos (mul_pos β.property hρ) L.property
  have hL := L.property.ne'
  have hβ := β.property.ne'
  have hs := (Real.sqrt_pos.mpr hq).ne'
  have he : β.val * N * ‖(Real.sqrt (β.val*ρ*L.val))⁻¹ • t‖^2 / L.val^2 =
      N * ‖t‖^2 / (ρ*L.val^3) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hq.le]
    field_simp
  have hb := hmain N L a β hstd ((Real.sqrt (β.val*ρ*L.val))⁻¹ • t)
  rw [show scaledWinding N L (Real.sqrt (β.val*ρ*L.val))⁻¹ =
    (fun s => (Real.sqrt (β.val*ρ*L.val))⁻¹ • winding N L s) from rfl, laplace_smul]
  simpa only [gaussianBound, he] using hb

theorem density_majorant : DensityMajorantStatement := by
  intro N L ρ hρ hconv
  obtain ⟨M, hM⟩ := hconv.bddAbove_range
  refine ⟨max M 1 / ρ, div_pos (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hρ, ?_⟩
  intro k
  rw [div_mul_cancel₀ _ hρ.ne']
  exact (hM (mem_range_self k)).trans (le_max_left M 1)

theorem generic_radial_moment : GenericRadialMomentStatement := by
  intro ν q hq hsg p hp
  let := hsg.1
  let c : ℝ≥0 := ⟨2*q, by positivity⟩
  have hscalar (i : Fin 3) : ProbabilityTheory.HasSubgaussianMGF (fun x : R3 => x i) c ν := by
    apply SFLean.Normal.Scalar.hasSubgaussianMGF_of_lintegral
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable) c
    intro s
    change (∫⁻ x : R3, ENNReal.ofReal (Real.exp (s*x i)) ∂ν) ≤
      ENNReal.ofReal (Real.exp ((2*q)*s^2/2))
    have hb := hsg.2 (s • EuclideanSpace.single i 1)
    have hn : ‖s • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = s^2 := by
      simp [norm_smul, PiLp.norm_single, Real.norm_eq_abs]
    have hi (x : R3) : inner ℝ (s • EuclideanSpace.single i 1) x = s*x i := by
      simp [real_inner_smul_left, EuclideanSpace.inner_single_left]
    simpa only [laplace, id_eq, hi, hn,
      show ∀ s : ℝ, 2*q*s^2/2 = q*s^2 by intro s; ring] using hb
  have hp0 : 0 < p := by linarith
  have hΓ := (Real.Gamma_pos_of_pos (show 0 < p/2 by positivity)).le
  have hb : 0 ≤ p*(4*q)^(p/2)*Real.Gamma (p/2) := by positivity
  have hm (i : Fin 3) :
      (∫⁻ x : R3, ENNReal.ofReal (|x i|^p) ∂ν) ≤
        ENNReal.ofReal (p*(4*q)^(p/2)*Real.Gamma (p/2)) := by
    have hcp : 0 < (c : ℝ) := by change 0 < 2*q; positivity
    have h := SFLean.Normal.Scalar.moment_le
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable) (hscalar i)
      hcp hp0
    change (∫⁻ x : R3, ENNReal.ofReal (|x i|^p) ∂ν) ≤
      ENNReal.ofReal (p*(2*(2*q))^(p/2)*Real.Gamma (p/2)) at h
    simpa only [show 2*(2*q) = 4*q by ring] using h
  have hint (i : Fin 3) : Integrable (fun x : R3 => |x i|^p) ν := by
    refine ⟨(by fun_prop : Measurable (fun x : R3 => |x i|^p)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all ν fun (x : R3) => Real.rpow_nonneg (abs_nonneg (x i)) p)]
    exact (hm i).trans_lt ENNReal.ofReal_lt_top
  simpa only [radialMoment, id_eq, mul_assoc] using
    SFLean.Normal.ScalingUpper.norm_moment_le ν id hp hb hint hm

theorem main_scaled_moment : MainScaledMomentStatement := by
  intro hmain hgeneric N L a ρ d p β hstd hρ hd hdens hp
  have hreg := (hmain N L a β hstd).1
  let := hreg.2.2.1
  let r : ℝ := (Real.sqrt (β.val*ρ*L.val))⁻¹
  have hsg : SubgaussianLaw (scaledLaw N L a β r) d := by
    refine ⟨by change IsProbabilityMeasure ((bose N L a β).map (scaledWinding N L r)); infer_instance, ?_⟩
    intro t
    rw [laplace_scaledLaw N L a β r hreg.2.2.2.1]
    have hb := main_scaled_mgf (assemble_main_winding hmain) N L a ρ β hstd hρ t
    apply hb.trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hratio : (N : ℝ) / (ρ*L.val^3) ≤ d := by
      apply (div_le_iff₀ (mul_pos hρ (pow_pos L.property _))).2
      have he : (N : ℝ) ≤ d*ρ*L.val^3 :=
        (div_le_iff₀ (pow_pos L.property _)).mp hdens
      nlinarith
    calc
      _ = ((N : ℝ)/(ρ*L.val^3)) * ‖t‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  have hb := hgeneric _ d hd hsg p hp
  unfold radialMoment scaledLaw at hb
  rw [lintegral_map (by fun_prop) (scaled_measurable N L r hreg.2.2.2.1)] at hb
  exact hb

theorem upper_from_main (hmain : ThmIdSubgaussianStatement) : UniversalScalingUpperStatement :=
  assemble_main_scaling_upper hmain main_scaled_mgf density_majorant generic_radial_moment main_scaled_moment

theorem printed_upper_from_main (hmain : ThmIdSubgaussianStatement) :
    CorMainWindingScalingUpperStatement :=
  assemble_printed_main_scaling_upper (upper_from_main hmain)

end SFLean.Full.Winding
