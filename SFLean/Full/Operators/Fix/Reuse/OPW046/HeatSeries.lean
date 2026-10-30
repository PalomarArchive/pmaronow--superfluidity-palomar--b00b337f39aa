module

public import SFLean.Full.Operators.Easy
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-! Spectral series estimates for a complete ambient inner-product space. -/

noncomputable section

open Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Operators.Fix.Reuse.OPW046

open SFLean.Full.Operators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

omit [CompleteSpace H] in
theorem heat_weights_summable (D : Set (FormJet H ι)) q
    (hf : finiteLevels scalar D q) (t : ℝ) (ht : heatSum scalar D q t ≠ ⊤) :
    Summable (fun k : ℕ => Real.exp (-t * (minmax scalar D q k).toReal)) := by
  have h := ENNReal.summable_toReal ht
  simpa only [heatWeight, ite_eq_right (hf _).2, ite_eq_right (hf _).1,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] using h

theorem heat_rankOne_summable (D : Set (FormJet H ι)) q b
    (hu : ∃ u, IsMinmaxEigenfamily D q b u) (t : ℝ)
    (ht : heatSum scalar D q t ≠ ⊤) :
    Summable (fun k : ℕ =>
      (Real.exp (-t * (minmax scalar D q k).toReal) : ℂ) •
        InnerProductSpace.rankOne ℂ (scalar (spectralJets D q b k))
          (scalar (spectralJets D q b k))) := by
  have hs := spectralJets_spec D q b hu
  refine (heat_weights_summable D q hs.1 t ht).of_norm_bounded fun k => ?_
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), InnerProductSpace.norm_rankOne,
    hs.2.2.1.norm_eq_one, mul_one]
  exact le_rfl

theorem heat_hasSum_apply (D : Set (FormJet H ι)) q b
    (hu : ∃ u, IsMinmaxEigenfamily D q b u) (t : ℝ)
    (ht : heatSum scalar D q t ≠ ⊤) (f : H) :
    HasSum (fun k : ℕ =>
      (Real.exp (-t * (minmax scalar D q k).toReal) : ℂ) •
        (inner ℂ (scalar (spectralJets D q b k)) f • scalar (spectralJets D q b k)))
      (heatOperator D q b t f) := by
  simpa only [heatOperator, ContinuousLinearMap.apply_apply, smul_apply,
    InnerProductSpace.rankOne_apply] using
    (heat_rankOne_summable D q b hu t ht).hasSum.mapL
      (ContinuousLinearMap.apply ℂ H f)

theorem heat_spectral_action (D : Set (FormJet H ι)) q b
    (hu : ∃ u, IsMinmaxEigenfamily D q b u) (t : ℝ)
    (ht : heatSum scalar D q t ≠ ⊤) (k : ℕ) :
    heatOperator D q b t (scalar (spectralJets D q b k)) =
      (Real.exp (-t * (minmax scalar D q k).toReal) : ℂ) •
        scalar (spectralJets D q b k) := by
  classical
  have hon := (spectralJets_spec D q b hu).2.2.1
  apply (heat_hasSum_apply D q b hu t ht _).unique
  convert hasSum_ite_eq k
    ((Real.exp (-t * (minmax scalar D q k).toReal) : ℂ) •
      scalar (spectralJets D q b k)) using 1
  funext j
  rw [orthonormal_iff_ite.mp hon]
  by_cases hj : j = k
  · subst j
    simp
  · simp [hj]

theorem heat_comp (D : Set (FormJet H ι)) q b
    (hu : ∃ u, IsMinmaxEigenfamily D q b u)
    (hf : ∀ t : ℝ, 0 < t → heatSum scalar D q t ≠ ⊤)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    heatOperator D q b (s + t) =
      (heatOperator D q b s).comp (heatOperator D q b t) := by
  ext f
  change heatOperator D q b (s + t) f = heatOperator D q b s (heatOperator D q b t f)
  apply (heat_hasSum_apply D q b hu (s + t) (hf _ (add_pos hs ht)) f).unique
  convert (heat_hasSum_apply D q b hu t (hf t ht) f).mapL
    (heatOperator D q b s) using 1
  funext k
  simp only [ContinuousLinearMap.map_smul, heat_spectral_action D q b hu s (hf s hs),
    smul_smul]
  congr 1
  rw [show -(s + t) * (minmax scalar D q k).toReal =
    -t * (minmax scalar D q k).toReal + -s * (minmax scalar D q k).toReal by ring,
    Real.exp_add, Complex.ofReal_mul]
  ring

omit [CompleteSpace H] in
theorem orthonormal_norm_sum_sq {v : ℕ → H} (hv : Orthonormal ℂ v)
    (a : ℕ → ℂ) (S : Finset ℕ) :
    ‖∑ k ∈ S, a k • v k‖ ^ 2 = ∑ k ∈ S, ‖a k‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hv.inner_sum]
  change (∑ i ∈ S, starRingEnd ℂ (a i) * a i).re = _
  simp [Complex.conj_mul', ← Complex.ofReal_pow]

omit [CompleteSpace H] in
theorem orthonormal_multiplier_bound {v : ℕ → H} (hv : Orthonormal ℂ v)
    (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ k, ‖w k‖ ≤ C)
    (f z : H) (hz : HasSum (fun k => w k • (inner ℂ (v k) f • v k)) z) :
    ‖z‖ ≤ C * ‖f‖ := by
  apply le_of_tendsto hz.norm
  apply Eventually.of_forall
  intro S
  have hsq : ‖∑ k ∈ S, w k • (inner ℂ (v k) f • v k)‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
    simp only [smul_smul]
    rw [orthonormal_norm_sum_sq hv]
    calc
      ∑ k ∈ S, ‖w k * inner ℂ (v k) f‖ ^ 2
          ≤ ∑ k ∈ S, C ^ 2 * ‖inner ℂ (v k) f‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro k hk
            rw [norm_mul, mul_pow]
            gcongr
            exact hw k
      _ = C ^ 2 * ∑ k ∈ S, ‖inner ℂ (v k) f‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ C ^ 2 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left
        (hv.sum_inner_products_le f) (sq_nonneg C)
      _ = (C * ‖f‖) ^ 2 := (mul_pow C ‖f‖ 2).symm
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg f))).mp hsq

end SFLean.Full.Operators.Fix.Reuse.OPW046
