module

public import SFLean.W.CFIX02.FormEvolution
public import SFLean.W.CFIX02.ShiftedEvolution

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.CFIX02
open SFLean.Full.Contrib.HFKA05

variable {J H : Type} [AddCommGroup J] [Module ℂ J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def shiftedFormPair (s : J →ₗ[ℂ] H) (b : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (M : ℝ) :
    J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ :=
  b + (M : ℂ) • ((innerₛₗ ℂ).comp s).compl₂ s

theorem shiftedFormPair_apply (s : J →ₗ[ℂ] H) (b : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ)
    (M : ℝ) (u v : J) :
    shiftedFormPair s b M u v = b u v + (M : ℂ) * inner ℂ (s u) (s v) := rfl

theorem field_form_eigenvector (s : J →ₗ[ℂ] H) (b : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (q : J → ℝ)
    (hb : ∀ u v, b u v = star (b v u)) (hq : ∀ u, b u u = (q u : ℂ))
    (P : ℝ → H →L[ℂ] H) (M : ℝ) (hP : HeatEvolutionStatement P M)
    (hdom : ∀ g : H,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖g‖^2 - Real.exp (-M*t) * (inner ℂ g (P t g)).re ≤ C*t) →
      ∃ u : J, s u = g)
    (hd : ∀ u : J, Tendsto (fun t : ℝ => t⁻¹ * quadraticDefect (P t) (s u))
      (𝓝[>] 0) (𝓝 (q u)))
    (e : J) (a : ℝ) (he : ∀ v, b v e = (a : ℂ) * inner ℂ (s v) (s e))
    (he1 : ‖s e‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    P t (s e) = (Real.exp (-t*a) : ℂ) • s e := by
  let K := shiftedEvolution P M
  let B := shiftedFormPair s b M
  let Q := fun u => q u + M * ‖s u‖^2
  have hB (u v : J) : B u v = star (B v u) := by
    dsimp only [B]
    simp only [shiftedFormPair_apply, map_add, map_mul, Complex.star_def,
      Complex.conj_ofReal, inner_conj_symm]
    rw [← Complex.star_def, ← hb u v]
  have hQ (u : J) : B u u = (Q u : ℂ) := by
    rw [shiftedFormPair_apply, hq, inner_self_eq_norm_sq_to_K]
    change (q u : ℂ) + (M : ℂ) * (‖s u‖ : ℂ)^2 = (Q u : ℂ)
    dsimp only [Q]
    push_cast
    rfl
  have heB (v : J) : B v e = ((a+M : ℝ) : ℂ) * inner ℂ (s v) (s e) := by
    rw [shiftedFormPair_apply, he]
    push_cast
    ring
  have hK := contraction_form_eigenvector s B Q hB hQ K
    (shiftedEvolution_zero P M hP) (shiftedEvolution_add P M hP)
    (shiftedEvolution_continuous P M hP) (shiftedEvolution_selfAdjoint P M hP)
    (shiftedEvolution_contraction P M hP) (fun g hg => hdom g (by
      simpa only [K, quadraticDefect, shiftedEvolution, ContinuousLinearMap.smul_apply,
        inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] using hg))
    (fun u => shiftedEvolution_energy P M hP (s u) (q u) (hd u)) e (a+M) heB he1 t ht
  calc
    P t (s e) = (Real.exp (M*t) : ℂ) • K t (s e) := by
      dsimp only [K, shiftedEvolution]
      rw [ContinuousLinearMap.smul_apply, smul_smul, ← Complex.ofReal_mul,
        ← Real.exp_add]
      simp
    _ = (Real.exp (-t*a) : ℂ) • s e := by
      rw [hK, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3
      ring

end SFLean.Full.W.CFIX02
