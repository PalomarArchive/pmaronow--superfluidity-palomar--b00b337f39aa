module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section
open scoped BigOperators Topology
open Set Filter

namespace SFLean.Full.W.AMM26

def logQuadratic {H : Type*} [NormedAddCommGroup H] (z : H) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2)

theorem logQuadratic_lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : LipschitzWith 1 (logQuadratic (H := H)) := by
  have hd (z : H) : HasFDerivAt logQuadratic
      ((1 / 2 : ℝ) • ((1 + ‖z‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ z))) z := by
    convert! (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1).log
      (by positivity)).const_mul (1 / 2) using 1
    simp only [two_smul]
  apply lipschitzWith_of_nnnorm_fderiv_le (fun z => (hd z).differentiableAt)
  intro z
  change ‖fderiv ℝ logQuadratic z‖ ≤ (1 : ℝ)
  rw [(hd z).fderiv]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    abs_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 1 + ‖z‖ ^ 2)),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), innerSL_apply_norm]
  have hz : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
  have hdiv := (div_le_one (by positivity : (0:ℝ) < 1 + ‖z‖ ^ 2)).mpr hz
  convert hdiv using 1
  ring

theorem weighted_cutoff_lipschitz {X I : Type*} [PseudoMetricSpace X] [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (p : I → X → ℝ)
    (hp : ∀ i, LipschitzWith 1 (p i)) :
    LipschitzWith ⟨Real.sqrt (∑ i, w i), Real.sqrt_nonneg _⟩
      (fun x => (WithLp.toLp 2 (fun i => Real.sqrt (w i) * p i x) :
        EuclideanSpace ℝ I)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [EuclideanSpace.dist_eq]
  change Real.sqrt (∑ i, dist (Real.sqrt (w i) * p i x)
    (Real.sqrt (w i) * p i y) ^ 2) ≤ Real.sqrt (∑ i, w i) * dist x y
  rw [← Real.sqrt_sq (dist_nonneg (x := x) (y := y)), ← Real.sqrt_mul
    (Finset.sum_nonneg (fun i _ => hw i))]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Real.dist_eq, ← mul_sub, abs_mul, mul_pow, sq_abs, Real.sq_sqrt (hw i)]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.dist_eq] using (hp i).dist_le_mul x y) 2

theorem weighted_log_lipschitz {X I : Type*} [PseudoMetricSpace X] [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (p : I → X → ℝ)
    (hp : ∀ i, LipschitzWith 1 (p i)) :
    LipschitzWith ⟨Real.sqrt (∑ i, w i), Real.sqrt_nonneg _⟩
      (fun x => (1 / 2 : ℝ) * Real.log (1 + ∑ i, w i * p i x ^ 2)) := by
  have h := logQuadratic_lipschitz.comp (weighted_cutoff_lipschitz w hw p hp)
  have heq : (fun x => (1 / 2 : ℝ) * Real.log (1 + ∑ i, w i * p i x ^ 2)) =
      logQuadratic ∘ (fun x => (WithLp.toLp 2 (fun i => Real.sqrt (w i) * p i x) :
        EuclideanSpace ℝ I)) := by
    funext x
    change _ = logQuadratic _
    unfold logQuadratic
    rw [EuclideanSpace.norm_sq_eq]
    congr 3
    apply Finset.sum_congr rfl
    intro i _
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw i)]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [congrFun heq x, congrFun heq y]
  calc
    _ ≤ _ := h.dist_le_mul x y
    _ = _ := by
      change (1 * Real.sqrt (∑ i, w i)) * dist x y = Real.sqrt (∑ i, w i) * dist x y
      ring

theorem localized_log_gradient {X I : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p : I → X → ℝ) (hp : ∀ i, LipschitzWith 1 (p i)) (O : I → Set X)
    (hz : ∀ i x, x ∉ O i → ∀ᶠ y in 𝓝 x, p i y = 0) (x : X) :
    ‖fderiv ℝ (fun y => (1 / 2 : ℝ) * Real.log (1 + ∑ i, w i * p i y ^ 2)) x‖ ^ 2 ≤
      ∑ i, w i * (O i).indicator (fun _ => 1) x := by
  classical
  let v : I → ℝ := fun i => if x ∈ O i then w i else 0
  have hv (i) : 0 ≤ v i := by
    dsimp [v]
    split_ifs
    · exact hw i
    · exact le_rfl
  have heq : (fun y => (1 / 2 : ℝ) * Real.log (1 + ∑ i, w i * p i y ^ 2)) =ᶠ[𝓝 x]
      (fun y => (1 / 2 : ℝ) * Real.log (1 + ∑ i, v i * p i y ^ 2)) := by
    have hi (i) : ∀ᶠ y in 𝓝 x, w i * p i y ^ 2 = v i * p i y ^ 2 := by
      by_cases hx : x ∈ O i
      · exact Eventually.of_forall (fun _ => by simp [v, hx])
      · filter_upwards [hz i x hx] with y hy
        simp [v, hx, hy]
    filter_upwards [Filter.eventually_all.mpr hi] with y hy
    simp only [hy]
  rw [heq.fderiv_eq]
  have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (weighted_log_lipschitz v hv p hp)
  change ‖fderiv ℝ (fun y => (1 / 2 : ℝ) *
    Real.log (1 + ∑ i, v i * p i y ^ 2)) x‖ ≤ Real.sqrt (∑ i, v i) at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => hv i))] at hs
  convert hs using 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x ∈ O i <;> simp [v, hx]

end SFLean.Full.W.AMM26
