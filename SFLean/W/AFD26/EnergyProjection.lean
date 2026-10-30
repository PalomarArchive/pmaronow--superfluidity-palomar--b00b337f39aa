module

public import SFLean.W.THX006.JetReconstruction
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.AFD26

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem orthogonal_projection_sum_le (a : ℕ → H) (g : H)
    (ho : ∀ n m, n ≠ m → inner ℂ (a n) (a m) = 0)
    (hp : ∀ n, inner ℂ (a n) g = inner ℂ (a n) (a n)) (s : Finset ℕ) :
    (∑ n ∈ s, ‖a n‖ ^ 2) ≤ ‖g‖ ^ 2 := by
  have hdiag : inner ℂ (∑ n ∈ s, a n) (∑ n ∈ s, a n) =
      ∑ n ∈ s, inner ℂ (a n) (a n) := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro n hn
    rw [inner_sum]
    exact Finset.sum_eq_single n (fun m _ hmn => ho n m hmn.symm)
      (fun h => (h hn).elim)
  have hproj : inner ℂ (∑ n ∈ s, a n) g =
      inner ℂ (∑ n ∈ s, a n) (∑ n ∈ s, a n) := by
    rw [sum_inner, hdiag]
    exact Finset.sum_congr rfl (fun n _ => hp n)
  have hn := norm_inner_le_norm (𝕜 := ℂ) (∑ n ∈ s, a n) g
  rw [hproj, inner_self_eq_norm_sq_to_K] at hn
  simp only [norm_pow, RCLike.norm_ofReal, abs_norm] at hn
  have hle : ‖∑ n ∈ s, a n‖ ≤ ‖g‖ := by
    nlinarith [norm_nonneg (∑ n ∈ s, a n), norm_nonneg g]
  have hs : ‖∑ n ∈ s, a n‖ ^ 2 = ∑ n ∈ s, ‖a n‖ ^ 2 := by
    have hh := congrArg (RCLike.re : ℂ → ℝ) hdiag
    simpa only [inner_self_eq_norm_sq_to_K, map_sum, RCLike.re_ofReal_pow] using hh
  rw [← hs]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

theorem orthogonal_projection_summable (a : ℕ → H) (g : H)
    (ho : ∀ n m, n ≠ m → inner ℂ (a n) (a m) = 0)
    (hp : ∀ n, inner ℂ (a n) g = inner ℂ (a n) (a n)) :
    Summable (fun n => ‖a n‖ ^ 2) := by
  exact summable_of_sum_le (fun n => sq_nonneg ‖a n‖)
    (fun s => orthogonal_projection_sum_le a g ho hp s)

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace H]

def coefficientVector (μ : Measure Ω) (v : Ω → E) (hv : MemLp v 2 μ)
    (f : E) (a : H) : Lp H 2 μ :=
  ((ContinuousLinearMap.toSpanSingleton ℂ a).comp_memLp'
    (MemLp.const_inner f hv)).toLp (fun x => inner ℂ f (v x) • a)

omit [CompleteSpace H] in
theorem coefficientVector_coe {μ : Measure Ω} {v : Ω → E} (hv : MemLp v 2 μ)
    (f : E) (a : H) :
    coefficientVector μ v hv f a =ᵐ[μ] fun x => inner ℂ f (v x) • a :=
  MemLp.coeFn_toLp _

theorem coefficientVector_inner {μ : Measure Ω} {v : Ω → E} (hv : MemLp v 2 μ)
    (f h : E) (a b : H) :
    inner ℂ (coefficientVector μ v hv f a) (coefficientVector μ v hv h b) =
      (∫ x, inner ℂ (v x) f * inner ℂ h (v x) ∂μ) * inner ℂ a b := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, (inner ℂ (v x) f * inner ℂ h (v x)) * inner ℂ a b ∂μ := by
      apply integral_congr_ae
      filter_upwards [coefficientVector_coe hv f a, coefficientVector_coe hv h b]
        with x hx hy
      rw [hx, hy, inner_smul_left, inner_smul_right, inner_conj_symm]
      ring
    _ = _ := integral_mul_const _ _

theorem coefficientVector_inner_function {μ : Measure Ω} {v : Ω → E}
    (hv : MemLp v 2 μ) (f : E) (a : H) (G : Lp H 2 μ) :
    inner ℂ (coefficientVector μ v hv f a) G =
      inner ℂ a (∫ x, inner ℂ (v x) f • G x ∂μ) := by
  have hi : Integrable (fun x => inner ℂ (v x) f • G x) μ :=
    memLp_one_iff_integrable.mp ((hv.inner_const f).smul (Lp.memLp G))
  rw [← integral_inner (𝕜 := ℂ) hi a, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coefficientVector_coe hv f a] with x hx
  rw [hx, inner_smul_left, inner_smul_right, inner_conj_symm]

end SFLean.Full.W.AFD26
