module

public import SFLean.W.CC01.CFK.KilledGenerator

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.CFK

theorem generator_pairing_re {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (t : ℝ) (g k : H) :
    (inner ℂ (((t⁻¹ : ℝ) : ℂ) • (g - k)) g).re =
      t⁻¹ * (‖g‖ ^ 2 - (inner ℂ g k).re) := by
  have hs : (inner ℂ g g).re = ‖g‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) g).symm
  rw [inner_smul_left]
  rw [show (starRingEnd ℂ) ((t⁻¹ : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) by simp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, inner_sub_left, Complex.sub_re, hs]
  rw [show (inner ℂ k g).re = (inner ℂ g k).re from inner_re_symm (𝕜 := ℂ) _ _]

theorem form_norm_sq (N : ℕ) (U : Set R3) (a : ℝ) (v : formSubmodule N U a) :
    ‖v‖ ^ 2 = ‖formEmbedding N U a v‖ ^ 2 + kinetic (v : ContainerJet N) := by
  change ‖(v : ContainerJet N)‖ ^ 2 =
    ‖(formEmbedding N U a v : ContainerL2 N)‖ ^ 2 + kinetic (v : ContainerJet N)
  rw [show (formEmbedding N U a v : ContainerL2 N) = scalar (v : ContainerJet N) from rfl]
  have h := congrArg Complex.re (form_inner N U a v v)
  simpa [kineticPair, kinetic, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h

/-- On a smooth test the killed deficit bound already controls its actual kinetic energy. -/
theorem smooth_kinetic_le_of_killed_defect (N : ℕ) (hN : 0 < N)
    (U : Set R3) (a : ℝ) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (ha : 0 < a) (hne : (containerAllowed N U a).Nonempty)
    (v : formSubmodule N U a) (hv : (v : ContainerJet N) ∈ containerSmoothJets N U a)
    (C : ℝ)
    (hC : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖formEmbedding N U a v‖ ^ 2 -
        (inner ℂ (formEmbedding N U a v)
          (transition N U a hU hb t (formEmbedding N U a v))).re ≤ C * t) :
    kinetic (v : ContainerJet N) ≤ C := by
  have h := smoothWeakGenerator_holds N hN U a hU hb ha hne v hv v
  have hk : (kineticPair (v : ContainerJet N) (v : ContainerJet N)).re =
      kinetic (v : ContainerJet N) := by
    simp [kineticPair, kinetic, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have hh : Tendsto (fun n => (generatorTime n)⁻¹ * (‖formEmbedding N U a v‖ ^ 2 -
      (inner ℂ (formEmbedding N U a v)
        (transition N U a hU hb (generatorTime n) (formEmbedding N U a v))).re))
      atTop (𝓝 (kinetic (v : ContainerJet N))) := by
    have hr := Complex.continuous_re.continuousAt.tendsto.comp h
    rw [hk] at hr
    convert hr using 1
    funext n
    exact (generator_pairing_re (generatorTime n) (formEmbedding N U a v) _).symm
  apply le_of_tendsto hh
  apply Eventually.of_forall
  intro n
  have H := mul_le_mul_of_nonneg_left
    (hC _ (generatorTime_pos n) (generatorTime_le_one n))
    (inv_nonneg.mpr (generatorTime_pos n).le)
  calc
    _ ≤ (generatorTime n)⁻¹ * (C * generatorTime n) := H
    _ = C := by field_simp [(generatorTime_pos n).ne']

theorem smooth_graph_bound_of_killed_defect (N : ℕ) (hN : 0 < N)
    (U : Set R3) (a : ℝ) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (ha : 0 < a) (hne : (containerAllowed N U a).Nonempty)
    (v : formSubmodule N U a) (hv : (v : ContainerJet N) ∈ containerSmoothJets N U a)
    (C : ℝ)
    (hC : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖formEmbedding N U a v‖ ^ 2 -
        (inner ℂ (formEmbedding N U a v)
          (transition N U a hU hb t (formEmbedding N U a v))).re ≤ C * t) :
    ‖v‖ ^ 2 ≤ ‖formEmbedding N U a v‖ ^ 2 + C := by
  rw [form_norm_sq]
  exact add_le_add_right
    (smooth_kinetic_le_of_killed_defect N hN U a hU hb ha hne v hv C hC) _

end SFLean.Full.W.CC01.CFK
