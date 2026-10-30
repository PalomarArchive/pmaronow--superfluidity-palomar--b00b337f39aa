module

public import SFLean.W.THW072.DensitySpectral

@[expose] public section

noncomputable section

open Classical MeasureTheory InnerProductSpace
open scoped BigOperators ENNReal Topology ComplexOrder

namespace SFLean.Full.W.THW072

open Thermal.Energy

set_option maxHeartbeats 800000 in
theorem operator_of_vectors {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {I : Type*}
    (v : I → H) (hv : HasSum (fun i => ‖v i‖ ^ 2) 1) :
    ∃ A : OAI.HardSphere.Density.Operator H,
      ∀ u z : H, inner ℂ u (A.toCLM z) =
        ∑' i, inner ℂ u (v i) * inner ℂ (v i) z := by
  let R : I → H →L[ℂ] H := fun i => rankOne ℂ (v i) (v i)
  have hs : Summable R := by
    apply Summable.of_norm
    simpa only [R, norm_rankOne, ← pow_two] using hv.summable
  let A : H →L[ℂ] H := ∑' i, R i
  have hpos : 0 ≤ A := tsum_nonneg fun i =>
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rankOne_self (v i))
  have hpair (u z : H) : inner ℂ u (A z) =
      ∑' i, inner ℂ u (v i) * inner ℂ (v i) z := by
    have h := ((ContinuousLinearMap.apply ℂ H z).hasSum hs.hasSum).mapL (innerSL ℂ u)
    symm
    simpa only [R, A, ContinuousLinearMap.apply_apply, innerSL_apply_apply,
      inner_right_rankOne_apply] using h.tsum_eq
  let b := OAI.HardSphere.Density.basis H
  have hrow (i : I) : HasSum (fun k => ‖inner ℂ (b k) (v i)‖ ^ 2) (‖v i‖ ^ 2) :=
    OAI.HardSphere.Density.parseval b (v i)
  have hd : Summable (fun t : I × OAI.HardSphere.Density.basisSet H =>
      ‖inner ℂ (b t.2) (v t.1)‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    refine ⟨fun i => (hrow i).summable, ?_⟩
    simpa only [(hrow _).tsum_eq] using hv.summable
  have hdiag (k : OAI.HardSphere.Density.basisSet H) :
      (inner ℂ (b k) (A (b k))).re = ∑' i, ‖inner ℂ (b k) (v i)‖ ^ 2 := by
    rw [hpair]
    have he (i : I) : inner ℂ (b k) (v i) * inner ℂ (v i) (b k) =
        ((‖inner ℂ (b k) (v i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm (v i) (b k), Complex.mul_conj]
      simp [Complex.normSq_eq_norm_sq]
    simp_rw [he]
    have h := (hd.prod_symm.prod_factor k).hasSum.mapL Complex.ofRealCLM
    exact (congrArg Complex.re h.tsum_eq).trans (by simp)
  have ht : HasSum (fun k => (inner ℂ (b k) (A (b k))).re) 1 := by
    simp_rw [hdiag]
    apply hd.prod_symm.prod.hasSum_iff.mpr
    calc
      (∑' k, ∑' i, ‖inner ℂ (b k) (v i)‖ ^ 2) =
          ∑' i, ∑' k, ‖inner ℂ (b k) (v i)‖ ^ 2 := hd.tsum_comm
      _ = ∑' i, ‖v i‖ ^ 2 := by
        apply tsum_congr
        intro i
        exact (hrow i).tsum_eq
      _ = 1 := hv.tsum_eq
  exact ⟨⟨A, hpos, ht⟩, hpair⟩

theorem stateOperator : StateOperatorStatement := by
  intro g r j O σ hσ
  let v : ℕ → Scalar g j := fun k => (Real.sqrt (σ.weight k) : ℂ) • (σ.vector k).1
  have hnorm (k : ℕ) : ‖v k‖ ^ 2 = σ.weight k := by
    by_cases hk : 0 < σ.weight k
    · simp only [v, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), (hσ.2.2.1 k hk).2,
        mul_one, Real.sq_sqrt (hσ.1 k)]
    · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
      simp only [v, hz, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  obtain ⟨A, hA⟩ := operator_of_vectors v (by simpa only [hnorm] using hσ.2.1)
  refine ⟨A, ?_⟩
  intro u z
  rw [hA]
  apply tsum_congr
  intro k
  change inner ℂ u (v k) * inner ℂ (v k) z =
    (σ.weight k : ℂ) * inner ℂ u (σ.vector k).1 * inner ℂ (σ.vector k).1 z
  simp only [v, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hsqrt : (Real.sqrt (σ.weight k) : ℂ) ^ 2 = (σ.weight k : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hσ.1 k)
  calc
    _ = (Real.sqrt (σ.weight k) : ℂ) ^ 2 *
        inner ℂ u (σ.vector k).1 * inner ℂ (σ.vector k).1 z := by ring
    _ = _ := by rw [hsqrt]

end SFLean.Full.W.THW072
