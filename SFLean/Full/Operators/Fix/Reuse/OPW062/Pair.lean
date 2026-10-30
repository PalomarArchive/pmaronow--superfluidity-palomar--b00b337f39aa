module

public import SFLean.Full.Operators.Representation
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.Operators.Fix.Reuse.OPW062

open SFLean.Full.Operators

section Abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem sesq_bound_of_diagonal (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hs : ∀ x y, B x y = star (B y x))
    (hp : ∀ x, 0 ≤ (B x x).re) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ x, (B x x).re ≤ M * ‖x‖ ^ 2) :
    ∀ x y, ‖B x y‖ ≤ M * ‖x‖ * ‖y‖ := by
  let core : PreInnerProductSpace.Core ℂ E :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => (hs x y).symm
      re_inner_nonneg := hp
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp }
  intro x y
  have hc := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ E _ _ _ core x y
  change ‖B x y‖ * ‖B y x‖ ≤ (B x x).re * (B y y).re at hc
  have hn : ‖B y x‖ = ‖B x y‖ := by rw [hs y x, norm_star]
  rw [hn] at hc
  have hm := mul_le_mul (hu x) (hu y) (hp y)
    (mul_nonneg hM (sq_nonneg ‖x‖))
  have hsq : ‖B x y‖ ^ 2 ≤ (M * ‖x‖ * ‖y‖) ^ 2 := by
    nlinarith [hc.trans hm]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end Abstract

section Jets
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

def scalarMap (Q : Submodule ℂ (FormJet H ι)) : Q →L[ℂ] H :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => H) none).comp Q.subtypeL

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem scalar_norm_le (u : FormJet H ι) : ‖scalar u‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u none

def pairOn (Q : Submodule ℂ (FormJet H ι))
    (q : FormJet H ι → ℝ) (b : FormJet H ι → FormJet H ι → ℂ)
    (hb : FormPairLaws (Q : Set _) b q) : Q →ₗ⋆[ℂ] Q →ₗ[ℂ] ℂ where
  toFun u :=
    { toFun := fun v => b u v
      map_add' := fun v w => hb.2.2.1 u u.property v v.property w w.property
      map_smul' := fun c v => hb.2.2.2 c u u.property v v.property }
  map_add' u v := by
    ext w
    change b (↑u + ↑v) ↑w = b ↑u ↑w + b ↑v ↑w
    rw [hb.2.1 _ (Q.add_mem u.property v.property) _ w.property,
      hb.2.2.1 _ w.property _ u.property _ v.property, star_add,
      ← hb.2.1 _ u.property _ w.property, ← hb.2.1 _ v.property _ w.property]
  map_smul' c u := by
    ext v
    change b (c • ↑u) ↑v = star c * b ↑u ↑v
    rw [hb.2.1 _ (Q.smul_mem c u.property) _ v.property,
      hb.2.2.2 c _ v.property _ u.property, star_mul',
      ← hb.2.1 _ u.property _ v.property]

def shiftedPair (Q : Submodule ℂ (FormJet H ι))
    (q : FormJet H ι → ℝ) (b : FormJet H ι → FormJet H ι → ℂ)
    (hb : FormPairLaws (Q : Set _) b q) (c : ℝ) : Q →ₗ⋆[ℂ] Q →ₗ[ℂ] ℂ :=
  pairOn Q q b hb + (c : ℂ) •
    ((innerₛₗ ℂ).comp (scalarMap Q).toLinearMap).compl₂ (scalarMap Q).toLinearMap

omit [CompleteSpace H] [Fintype ι] in
theorem shiftedPair_apply (Q : Submodule ℂ (FormJet H ι)) q b hb c (u v : Q) :
    shiftedPair Q q b hb c u v = b u v + (c : ℂ) *
      inner ℂ (scalar (u : FormJet H ι)) (scalar (v : FormJet H ι)) :=
  rfl

omit [CompleteSpace H] [Fintype ι] in
theorem shiftedPair_symm (Q : Submodule ℂ (FormJet H ι)) q b hb c (u v : Q) :
    shiftedPair Q q b hb c u v = star (shiftedPair Q q b hb c v u) := by
  simp only [shiftedPair_apply, star_add, star_mul', Complex.star_def,
    Complex.conj_ofReal, inner_conj_symm]
  rw [hb.2.1 _ u.property _ v.property]
  rfl

omit [CompleteSpace H] [Fintype ι] in
theorem shiftedPair_diagonal (Q : Submodule ℂ (FormJet H ι)) q b hb c (u : Q) :
    shiftedPair Q q b hb c u u =
      ((q u + c * ‖scalar (u : FormJet H ι)‖ ^ 2 : ℝ) : ℂ) := by
  rw [shiftedPair_apply, hb.1 _ u.property, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

omit [CompleteSpace H] in
theorem positive_shift (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (hq : IsClosedForm D q) :
    ∃ c δ M : ℝ, 0 < c ∧ 0 < δ ∧ 0 < M ∧
      ∀ u ∈ D, δ * ‖u‖ ^ 2 ≤ q u + c * ‖scalar u‖ ^ 2 ∧
        q u + c * ‖scalar u‖ ^ 2 ≤ M * ‖u‖ ^ 2 := by
  obtain ⟨c₀, A, B, hA, hB, hbounds⟩ := hq.2.2.2
  let c := max c₀ 0 + 1
  have hc : 0 < c := by dsimp [c]; linarith [le_max_right c₀ 0]
  have hcc : 0 ≤ c - c₀ := by dsimp [c]; linarith [le_max_left c₀ 0]
  refine ⟨c, A⁻¹, B + (c - c₀), hc, inv_pos.mpr hA,
    lt_of_lt_of_le hB (le_add_of_nonneg_right hcc), ?_⟩
  intro u hu
  obtain ⟨_, hl, hr⟩ := hbounds u hu
  have hscalar : ‖scalar u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (scalar_norm_le u)
  constructor
  · have hlow : A⁻¹ * ‖u‖ ^ 2 ≤ q u + c₀ * ‖scalar u‖ ^ 2 := by
      exact (inv_mul_le_iff₀ hA).mpr hl
    nlinarith [mul_nonneg hcc (sq_nonneg ‖scalar u‖)]
  · nlinarith [mul_le_mul_of_nonneg_left hscalar hcc]

end Jets
end SFLean.Full.Operators.Fix.Reuse.OPW062
