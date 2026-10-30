module

public import SFLean.W.NIX030.CoordinateSlices
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.NIX030
open SFLean.Full.Operators SFLean.Full.Normal

theorem project_add_basis (n : ℕ) (L : Length) (Y : Lift n) (p : Direction n) (t : ℝ) :
    project n L (Y + t • (Pi.single p.1 (Pi.single p.2 1) : Lift n)) =
      coordinateShift n L (project n L Y) p t := by
  classical
  ext i c
  by_cases hi : i = p.1 <;> by_cases hc : c = p.2 <;>
    simp [project, coordinateShift, hi, hc, Pi.single_apply, QuotientAddGroup.mk_add]

theorem basis_norm (n : ℕ) (p : Direction n) :
    ‖(Pi.single p.1 (Pi.single p.2 1) : Lift n)‖ = 1 := by
  rw [Pi.norm_single, Pi.norm_single]
  norm_num

theorem representative_line_mem (n : ℕ) (L : Length) (Z : Configuration n L)
    (p : Direction n) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    representative n L Z + t • (Pi.single p.1 (Pi.single p.2 1) : Lift n) ∈
      Icc (fun _ _ => (-1 : ℝ)) (fun _ _ => L.val + 1) := by
  haveI : Fact (0 < L.val) := ⟨L.property⟩
  rcases ht with ⟨ht₀, ht₁⟩
  constructor <;> intro i c
  all_goals
    have hrep := (AddCircle.equivIco L.val 0 (Z i c)).property
    simp only [mem_Ico, zero_add] at hrep
    by_cases hi : i = p.1 <;> by_cases hc : c = p.2 <;>
      (try simp only [hi, hc] at hrep) <;>
      simp [Pi.single_apply, hi, hc, representative] <;> linarith [L.property]

theorem test_slice_hasDerivAt (n : ℕ) (L : Length) (τ : Configuration n L → ℂ)
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)))
    (p : Direction n) (Z : Configuration n L) :
    HasDerivAt (fun t => τ (coordinateShift n L Z p t)) (torusDerivative n L τ p Z) 0 := by
  have h := (hτ.differentiable (by simp)).differentiableAt.hasFDerivAt.hasLineDerivAt
    (Pi.single p.1 (Pi.single p.2 1)) (x := representative n L Z)
  simpa only [HasLineDerivAt, project_add_basis, project_representative, torusDerivative] using h

theorem test_measurable (n : ℕ) (L : Length) (τ : Configuration n L → ℂ)
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y))) :
    Measurable τ := by
  have he : τ = (fun Y => τ (project n L Y)) ∘ representative n L := by
    ext Z
    simp only [Function.comp_apply, project_representative]
  rw [he]
  exact hτ.continuous.measurable.comp (representative_measurable n L)

theorem test_derivative_measurable (n : ℕ) (L : Length) (τ : Configuration n L → ℂ)
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)))
    (p : Direction n) : Measurable (torusDerivative n L τ p) :=
  ((hτ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp
    (representative_measurable n L)

theorem test_uniform_slice_lipschitz (n : ℕ) (L : Length) (τ : Configuration n L → ℂ)
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)))
    (p : Direction n) :
    ∃ K : ℝ≥0, ∀ Z, LipschitzOnWith K (fun t => τ (coordinateShift n L Z p t)) (Icc (-1) 1) := by
  obtain ⟨K, hK⟩ := hτ.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (fun _ _ => (-1 : ℝ)) (fun _ _ => L.val + 1)) isCompact_Icc
  refine ⟨K, fun Z => LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  have h := hK.dist_le_mul _ (representative_line_mem n L Z p s hs)
    _ (representative_line_mem n L Z p t ht)
  simpa only [project_add_basis, project_representative, dist_eq_norm,
    add_sub_add_left_eq_sub, ← sub_smul, norm_smul, basis_norm, mul_one] using h

theorem test_derivative_bound (n : ℕ) (L : Length) (τ : Configuration n L → ℂ)
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)))
    (p : Direction n) : ∃ K : ℝ≥0, ∀ Z, ‖torusDerivative n L τ p Z‖ ≤ K := by
  obtain ⟨K, hK⟩ := test_uniform_slice_lipschitz n L τ hτ p
  refine ⟨K, fun Z => ?_⟩
  have h := norm_deriv_le_of_lipschitzOn (x₀ := 0)
    (Icc_mem_nhds (by norm_num) (by norm_num)) (hK Z)
  rwa [(test_slice_hasDerivAt n L τ hτ p Z).deriv] at h

theorem test_bound (n : ℕ) (L : Length) (τ : Configuration n L → ℂ)
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y))) :
    ∃ C : ℝ, ∀ Z, ‖τ Z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact
    (Icc (fun _ _ => (-1 : ℝ)) (fun _ _ => L.val + 1) : Set (Lift n))).exists_bound_of_continuousOn
      hτ.continuous.continuousOn
  refine ⟨C, fun Z => ?_⟩
  have hZ : representative n L Z ∈
      Icc (fun _ _ => (-1 : ℝ)) (fun _ _ => L.val + 1) := by
    constructor <;> intro i c
    all_goals
      haveI : Fact (0 < L.val) := ⟨L.property⟩
      have hrep := (AddCircle.equivIco L.val 0 (Z i c)).property
      simp only [mem_Ico, zero_add] at hrep
      change _ ≤ _
      dsimp [representative]
      linarith
  simpa only [project_representative] using hC (representative n L Z) hZ

theorem test_integrable (n : ℕ) (L : Length) (τ : Configuration n L → ℂ)
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y))) :
    Integrable τ (torusLaw n L) := by
  haveI := torusLaw_finite n L
  obtain ⟨C, hC⟩ := test_bound n L τ hτ
  exact (integrable_const C).mono' (test_measurable n L τ hτ).aestronglyMeasurable (.of_forall hC)

theorem test_derivative_integrable (n : ℕ) (L : Length) (τ : Configuration n L → ℂ)
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)))
    (p : Direction n) : Integrable (torusDerivative n L τ p) (torusLaw n L) := by
  haveI := torusLaw_finite n L
  obtain ⟨K, hK⟩ := test_derivative_bound n L τ hτ p
  exact (integrable_const (K : ℝ)).mono'
    (test_derivative_measurable n L τ hτ p).aestronglyMeasurable (.of_forall hK)

theorem test_quotient_bound (n : ℕ) (L : Length) (τ : Configuration n L → ℂ)
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)))
    (p : Direction n) : ∃ K : ℝ≥0, ∀ Z t, t ∈ Icc (-1 : ℝ) 1 →
      ‖t⁻¹ • (τ (coordinateShift n L Z p t) - τ Z)‖ ≤ K := by
  obtain ⟨K, hK⟩ := test_uniform_slice_lipschitz n L τ hτ p
  refine ⟨K, fun Z t ht => ?_⟩
  by_cases ht0 : t = 0
  · subst t
    simpa using K.coe_nonneg
  have h := (hK Z).dist_le_mul t ht 0 (by constructor <;> norm_num)
  simp only [coordinateShift_zero, dist_eq_norm, sub_zero, Real.norm_eq_abs] at h
  calc
    ‖t⁻¹ • (τ (coordinateShift n L Z p t) - τ Z)‖ =
        |t|⁻¹ * ‖τ (coordinateShift n L Z p t) - τ Z‖ := by simp [norm_smul]
    _ ≤ |t|⁻¹ * ((K : ℝ) * |t|) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = K := by rw [mul_comm (K : ℝ), ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht0), one_mul]

theorem test_reverse_quotient_limit (n : ℕ) (L : Length) (τ g : Configuration n L → ℂ)
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)))
    (hg : Integrable g (torusLaw n L)) (p : Direction n) :
    Tendsto (fun t : ℝ => ∫ Z, (t⁻¹ • (τ (coordinateShift n L Z p (-t)) - τ Z)) * g Z
      ∂torusLaw n L) (𝓝[>] 0)
        (𝓝 (∫ Z, (-torusDerivative n L τ p Z) * g Z ∂torusLaw n L)) := by
  haveI : Fact (0 < L.val) := ⟨L.property⟩
  obtain ⟨K, hK⟩ := test_quotient_bound n L τ hτ p
  have hm := test_measurable n L τ hτ
  apply tendsto_integral_filter_of_dominated_convergence (fun Z => (K : ℝ) * ‖g Z‖)
  · filter_upwards with t
    apply AEStronglyMeasurable.mul ?_ hg.aestronglyMeasurable
    apply aestronglyMeasurable_const.fun_smul
    apply AEStronglyMeasurable.sub ?_ hm.aestronglyMeasurable
    exact (hm.comp (coordinateShift_preserving n L p (-t)).measurable).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    filter_upwards with Z
    rw [norm_mul]
    have h := hK Z (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have he : ‖t⁻¹ • (τ (coordinateShift n L Z p (-t)) - τ Z)‖ =
        ‖(-t)⁻¹ • (τ (coordinateShift n L Z p (-t)) - τ Z)‖ := by simp [norm_smul]
    rw [he]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · exact hg.norm.const_mul _
  · apply Eventually.of_forall
    intro Z
    have hZ : HasDerivAt (fun t => τ (coordinateShift n L Z p t))
        (torusDerivative n L τ p Z) (0 - 0) := by
      simpa using test_slice_hasDerivAt n L τ hτ p Z
    have hneg := hZ.comp_const_sub 0 0
    simpa only [zero_add, zero_sub, neg_zero, coordinateShift_zero] using
      hneg.tendsto_slope_zero_right.mul (tendsto_const_nhds (x := g Z))

end SFLean.Full.W.NIX030
