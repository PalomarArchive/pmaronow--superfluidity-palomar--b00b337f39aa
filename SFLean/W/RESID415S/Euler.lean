module

public import SFLean.W.RESID415S.Cone
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.RESID415S
open SFLean.Full.Contrib.RESID415S

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma inner_hasSum_of_mem_closure (e : ℕ → H) (he : Orthonormal ℂ e)
    (u z : H) (hz : z ∈ closure (Submodule.span ℂ (range e) : Set H)) :
    HasSum (fun k => inner ℂ u (e k) * inner ℂ (e k) z) (inner ℂ u z) := by
  let K := (Submodule.span ℂ (range e)).topologicalClosure
  let e' : ℕ → K := fun k =>
    ⟨e k, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self k))⟩
  have he' : Orthonormal ℂ e' := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp he i j
  have ht : (Submodule.span ℂ (range e'))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro w hw
    have hzero : ∀ k, inner ℂ (e k) (w : H) = 0 := fun k =>
      (Submodule.mem_orthogonal _ _).mp hw (e' k)
        (Submodule.subset_span (mem_range_self k))
    have hs : Submodule.span ℂ (range e) ≤ (innerSL ℂ (w : H)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact inner_eq_zero_symm.mpr (hzero k)
    have hK : K ≤ (innerSL ℂ (w : H)).ker :=
      Submodule.topologicalClosure_minimal _ hs (innerSL ℂ (w : H)).isClosed_ker
    exact Subtype.ext (inner_self_eq_zero.mp (hK w.property))
  let B := HilbertBasis.mkOfOrthogonalEqBot he' ht
  have hB (k : ℕ) : (B k : H) = e k := by
    exact congrArg Subtype.val
      (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot he' ht) k)
  have hinner (k : ℕ) : inner ℂ (B k) (⟨z, hz⟩ : K) = inner ℂ (e k) z := by
    change inner ℂ (B k : H) z = _
    rw [hB]
  have h := ((B.hasSum_repr ⟨z, hz⟩).mapL K.subtypeL).mapL (innerSL ℂ u)
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Submodule.subtypeL_apply, HilbertBasis.repr_apply_apply,
    Submodule.coe_smul, inner_smul_right, hB, hinner, mul_comm] using h

omit [CompleteSpace H] in
lemma iterate_coefficient (T : H →L[ℂ] H) (e : ℕ → H) (d : ℕ → ℂ)
    (hd : ∀ k f, inner ℂ (e k) (T f) = d k * inner ℂ (e k) f)
    (n : ℕ) (k : ℕ) (f : H) :
    inner ℂ (e k) ((T : H → H)^[n] f) = (d k)^n * inner ℂ (e k) f := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', hd, ih, pow_succ]; ring

end Hilbert

/-- Positive-energy Euler factors, with the zero index avoided explicitly. -/
def eulerFactor (E t : ℝ) (n : ℕ) : ℝ :=
  (1 + t * E / (n + 1 : ℝ))⁻¹ ^ (n + 1)

lemma eulerFactor_bounds {E t : ℝ} (hE : 0 ≤ E) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ eulerFactor E t n ∧ eulerFactor E t n ≤ 1 := by
  have hn : 0 < (n + 1 : ℝ) := by positivity
  have hb : 1 ≤ 1 + t * E / (n + 1 : ℝ) :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg ht hE) hn.le)
  exact ⟨pow_nonneg (inv_nonneg.mpr (by linarith)) _,
    pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hb)⟩

lemma eulerFactor_tendsto (E t : ℝ) :
    Tendsto (eulerFactor E t) atTop (𝓝 (Real.exp (-t * E))) := by
  have h := ((Real.tendsto_one_add_div_pow_exp (t * E)).comp
    (tendsto_add_atTop_nat 1)).inv₀ (Real.exp_ne_zero _)
  unfold eulerFactor
  simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, inv_pow, Real.exp_neg,
    neg_mul] using h

/-- Euler convergence for scalar spectral pairings requires only Bessel bounds. -/
lemma euler_pairing_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : ℕ → H) (he : Orthonormal ℂ e) (a : ℕ → ℝ) (b t : ℝ)
    (ha : ∀ k, 0 ≤ a k + b) (ht : 0 ≤ t) (u w : H) :
    Tendsto (fun n => ∑' k, (eulerFactor (a k + b) t n : ℂ) *
      inner ℂ u (e k) * inner ℂ (e k) w) atTop
      (𝓝 (∑' k, (Real.exp (-t * (a k + b)) : ℂ) *
        inner ℂ u (e k) * inner ℂ (e k) w)) := by
  apply tendsto_tsum_of_dominated_convergence
    ((he.inner_products_summable u).add (he.inner_products_summable w))
  · intro k
    exact ((Complex.continuous_ofReal.tendsto _).comp
      (eulerFactor_tendsto (a k + b) t)).mul_const _ |>.mul_const _
  · exact Eventually.of_forall fun n k => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (eulerFactor_bounds (ha k) ht n).1, norm_inner_symm u (e k)]
      have hh := mul_le_mul_of_nonneg_right (eulerFactor_bounds (ha k) ht n).2
        (mul_nonneg (norm_nonneg (inner ℂ (e k) u)) (norm_nonneg (inner ℂ (e k) w)))
      nlinarith [sq_nonneg (‖inner ℂ (e k) u‖ - ‖inner ℂ (e k) w‖)]

end SFLean.Full.W.RESID415S
