module

public import SFLean.W.RESID05.Series

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID05

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem orthogonal_sum_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ℕ → H) (ho : ∀ k l, k ≠ l → inner ℂ (f k) (f l) = 0)
    (s : Finset ℕ) : ‖∑ k ∈ s, f k‖ ^ 2 = ∑ k ∈ s, ‖f k‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, sum_inner]
  simp_rw [inner_sum]
  have hd (k : ℕ) (hk : k ∈ s) :
      (∑ l ∈ s, inner ℂ (f k) (f l)) = inner ℂ (f k) (f k) := by
    exact Finset.sum_eq_single k (fun l _ hl => ho k l (Ne.symm hl))
      (fun h => False.elim (h hk))
  simp only [Finset.sum_congr rfl hd, map_sum, inner_self_eq_norm_sq]

theorem rootTerm_scalar_orthogonal {g : Geometry} {j : ℕ} {r : ℝ} {σ : State g j}
    (hσ : stateValid r univ σ) (Z : Config j) (k l : ℕ) (hkl : k ≠ l) :
    inner ℂ (rootTerm σ k Z).1 (rootTerm σ l Z).1 = 0 := by
  by_cases hk : σ.weight k = 0
  · simp [rootTerm, hk]
  by_cases hl : σ.weight l = 0
  · simp [rootTerm, hl]
  have ho := hσ.2.2.2 k l
    (lt_of_le_of_ne (hσ.1 k) (Ne.symm hk)) (lt_of_le_of_ne (hσ.1 l) (Ne.symm hl)) hkl
  simp only [rootTerm, Prod.smul_fst, inner_smul_left, inner_smul_right, ho,
    mul_zero]

theorem rootTerm_scalar_norm_sq {g : Geometry} {j : ℕ} {r : ℝ} {σ : State g j}
    (hσ : stateValid r univ σ) (Z : Config j) (k : ℕ) :
    ‖(rootTerm σ k Z).1‖ ^ 2 = σ.weight k * ‖(σ.vector k).1 Z‖ ^ 2 := by
  simp only [rootTerm, Prod.smul_fst, norm_smul, norm_mul, mul_pow, norm_star,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hσ.1 k)]
  calc
    _ = (σ.weight k * ‖(σ.vector k).1‖ ^ 2) * ‖(σ.vector k).1 Z‖ ^ 2 := by ring
    _ = _ := by rw [SFLean.Full.W.THW025.weight_mul_norm_sq
      (SFLean.Full.W.THX006.stateValid_spectral hσ)]

theorem rootColumn_scalar_norm_sq {g : Geometry} {j : ℕ} {r : ℝ} {σ : State g j}
    (hσ : stateValid r univ σ) {Z : Config j}
    (hZ : Summable (fun k => ‖rootTerm σ k Z‖)) :
    ‖(rootColumn σ Z).1‖ ^ 2 = ∑' k, σ.weight k * ‖(σ.vector k).1 Z‖ ^ 2 := by
  have hv := hZ.of_norm.hasSum.mapL
    (ContinuousLinearMap.fst ℂ (Scalar g j) (Direction j → Scalar g j))
  change HasSum (fun k => (rootTerm σ k Z).1) (rootColumn σ Z).1 at hv
  have hsum : HasSum (fun k => ‖(rootTerm σ k Z).1‖ ^ 2)
      (‖(rootColumn σ Z).1‖ ^ 2) := by
    simpa only [HasSum, orthogonal_sum_norm_sq (fun k => (rootTerm σ k Z).1)
      (rootTerm_scalar_orthogonal hσ Z)] using hv.norm.pow 2
  exact hsum.tsum_eq.symm.trans (tsum_congr (rootTerm_scalar_norm_sq hσ Z))

theorem weighted_diagonal_series_integral {g : Geometry} {j : ℕ} {r : ℝ}
    {σ : State g j} (hσ : stateValid r univ σ)
    (f : Config j → ℝ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ X, |f X| ≤ C) :
    (∫ Z, f Z * (∑' k, σ.weight k * ‖(σ.vector k).1 Z‖ ^ 2) ∂configLaw g j) =
      expect σ f := by
  obtain ⟨C, hC⟩ := hb
  let μ := configLaw g j
  let a : ℕ → Config j → ℝ := fun k Z => f Z * (σ.weight k * ‖(σ.vector k).1 Z‖ ^ 2)
  have hi (k : ℕ) : Integrable (a k) μ := by
    exact (((Lp.memLp (σ.vector k).1).integrable_norm_pow
      (by norm_num : (2 : ℕ) ≠ 0)).const_mul (σ.weight k)).bdd_mul
        hf.aestronglyMeasurable (ae_of_all _ (fun Z => by
          simpa only [Real.norm_eq_abs] using hC Z))
  have hn (k : ℕ) : (∫ Z, ‖a k Z‖ ∂μ) ≤ C * σ.weight k := by
    calc
      _ ≤ ∫ Z, (C * σ.weight k) * ‖(σ.vector k).1 Z‖ ^ 2 ∂μ := by
        apply integral_mono (hi k).norm
          (((Lp.memLp (σ.vector k).1).integrable_norm_pow
            (by norm_num : (2 : ℕ) ≠ 0)).const_mul _)
        intro Z
        simp only [a, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hσ.1 k),
          abs_of_nonneg (sq_nonneg ‖(σ.vector k).1 Z‖)]
        calc
          _ ≤ C * (σ.weight k * ‖(σ.vector k).1 Z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (hC Z)
              (mul_nonneg (hσ.1 k) (sq_nonneg _))
          _ = _ := by ring
      _ = C * σ.weight k := by
        rw [integral_const_mul, SFLean.Full.W.THW023.scalar_norm_sq_integral]
        calc
          _ = C * (σ.weight k * ‖(σ.vector k).1‖ ^ 2) := by ring
          _ = _ := by rw [SFLean.Full.W.THW025.weight_mul_norm_sq
            (SFLean.Full.W.THX006.stateValid_spectral hσ)]
  have hs : Summable (fun k => ∫ Z, ‖a k Z‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hn
      (hσ.2.1.summable.mul_left C)
  have he (k : ℕ) : (∫ Z, a k Z ∂μ) =
      σ.weight k * ∫ Z, f Z * ‖(σ.vector k).1 Z‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun _ => by dsimp only [a]; ring)
  have hsum := (hasSum_integral_of_summable_integral_norm hi hs).tsum_eq
  simp only [he] at hsum
  have hstate := (SFLean.Full.W.THW023.StateLawStatement_holds _ _ _ _ _ hσ).2 f hf ⟨C, hC⟩
  rw [hstate.2]
  change (∫ Z, f Z * (∑' k, σ.weight k * ‖(σ.vector k).1 Z‖ ^ 2) ∂μ) = _
  rw [hsum]
  apply integral_congr_ae
  exact ae_of_all _ (fun Z => tsum_mul_left.symm)

theorem rootColumn_weighted_mass {g : Geometry} {j : ℕ} {r : ℝ} {σ : State g j}
    (hσ : stateValid r univ σ)
    (hs : Summable (fun k => Real.sqrt (σ.weight k) * ‖σ.vector k‖))
    (f : Config j → ℝ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ X, |f X| ≤ C) :
    (∫ Z, f Z * ‖(rootColumn σ Z).1‖ ^ 2 ∂configLaw g j) = expect σ f := by
  rw [← weighted_diagonal_series_integral hσ f hf hb]
  apply integral_congr_ae
  filter_upwards [rootTerm_ae_summable_norm hσ hs] with Z hZ
  rw [rootColumn_scalar_norm_sq hσ hZ]

end SFLean.Full.W.RESID05
