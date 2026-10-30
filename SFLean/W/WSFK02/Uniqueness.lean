module

public import SFLean.W.WSFK02.Correlation

@[expose] public section

/-! Self-adjointness recovers the vector action from its scalar correlation. -/

noncomputable section
set_option autoImplicit false
open Set Filter ContinuousLinearMap
open scoped Topology

namespace SFLean.Full.W.WSFK02
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.WSFK

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem semigroup_basis_action (K : Hamiltonian H I)
    (P : ℝ → H →L[ℂ] H) (M : ℝ) (hP : SpectralEnergyFamily K P M)
    (i : I) (t : ℝ) (ht : 0 ≤ t) :
    P t (K.basis i) = (Real.exp (-t * K.energy i) : ℂ) • K.basis i := by
  let w : ℝ := Real.exp (-t * K.energy i)
  have hcorr : (inner ℂ (K.basis i) (P t (K.basis i))).re = w :=
    basis_correlation K P M hP i t ht
  have hnorm : ‖P t (K.basis i)‖^2 = w^2 := by
    calc
      ‖P t (K.basis i)‖^2 =
          (inner ℂ (K.basis i) (P (t+t) (K.basis i))).re := by
        rw [hP.2.1 t t ht ht]
        change ‖P t (K.basis i)‖^2 =
          (inner ℂ (K.basis i) (P t (P t (K.basis i)))).re
        have hs : inner ℂ (P t (K.basis i)) (P t (K.basis i)) =
            inner ℂ (K.basis i) (P t (P t (K.basis i))) :=
          isSelfAdjoint_iff_isSymmetric.mp (hP.2.2.2.1 t ht)
            (K.basis i) (P t (K.basis i))
        exact (inner_self_re _).symm.trans (congrArg Complex.re hs)
      _ = Real.exp (-(t+t) * K.energy i) :=
        basis_correlation K P M hP i (t+t) (add_nonneg ht ht)
      _ = w^2 := by
        rw [show -(t+t) * K.energy i = -t * K.energy i + -t * K.energy i by ring,
          Real.exp_add]
        exact (pow_two w).symm
  have hcross : (inner ℂ (P t (K.basis i)) ((w : ℂ) • K.basis i)).re = w^2 := by
    rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, inner_re_swap, hcorr]
    ring
  have hw : ‖(w : ℂ) • K.basis i‖^2 = w^2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      K.basis.orthonormal.norm_eq_one, mul_one, sq_abs]
  have hz : ‖P t (K.basis i) - (w : ℂ) • K.basis i‖^2 = 0 := by
    have hn : ‖P t (K.basis i) - (w : ℂ) • K.basis i‖^2 =
        ‖P t (K.basis i)‖^2 -
        2 * (inner ℂ (P t (K.basis i)) ((w : ℂ) • K.basis i)).re +
        ‖(w : ℂ) • K.basis i‖^2 := norm_sub_sq (𝕜 := ℂ) _ _
    rw [hnorm, hcross, hw] at hn
    nlinarith
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (P t (K.basis i) - (w : ℂ) • K.basis i)]

theorem SpectralEnergyUniquenessStatement_holds :
    SFLean.Full.Contrib.WSFK.SpectralEnergyUniquenessStatement := by
  intro H I _ _ _ K hK P M _ hP t ht
  apply ContinuousLinearMap.ext_on (s := Set.range K.basis)
    ((Submodule.dense_iff_topologicalClosure_eq_top).mpr K.basis.dense_span)
  rintro _ ⟨i, rfl⟩
  rw [semigroup_basis_action K P M hP i t ht.le, SDX036.heat_basis K hK t ht i]

end SFLean.Full.W.WSFK02
