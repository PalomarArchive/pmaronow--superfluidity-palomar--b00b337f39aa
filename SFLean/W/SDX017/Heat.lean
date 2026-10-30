module

public import SFLean.Full.Thermal.Sandwich.Evolution
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators Topology
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.SDX017

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem heat_rankOne_summable (K : Hamiltonian H I) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) :
    Summable (fun i => (Real.exp (-t * K.energy i) : ℂ) •
      InnerProductSpace.rankOne ℂ (K.basis i) (K.basis i)) := by
  apply Summable.of_norm
  simpa only [norm_smul, InnerProductSpace.norm_rankOne,
    K.basis.orthonormal.norm_eq_one, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hK.2 t ht

theorem HeatActionStatement_holds (K : Hamiltonian H I) : HeatActionStatement K := by
  intro hK t ht f
  by_cases ht0 : t = 0
  · subst t
    simpa [heat, HilbertBasis.repr_apply_apply] using K.basis.hasSum_repr f
  · have hs := (heat_rankOne_summable K hK t (lt_of_le_of_ne ht (Ne.symm ht0))).hasSum
    have ha := hs.mapL (ContinuousLinearMap.apply ℂ H f)
    simpa [heat, ht0, InnerProductSpace.rankOne_apply, smul_smul] using ha

theorem heat_coefficient (K : Hamiltonian H I) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 ≤ t) (f : H) (i : I) :
    inner ℂ (K.basis i) (heat K t f) =
      (Real.exp (-t * K.energy i) : ℂ) * inner ℂ (K.basis i) f := by
  classical
  have hs := (HeatActionStatement_holds K hK t ht f).mapL (innerSL ℂ (K.basis i))
  have he : (fun j => (innerSL ℂ (K.basis i))
      (((Real.exp (-t * K.energy j) : ℂ) * inner ℂ (K.basis j) f) • K.basis j)) =
      fun j => if j = i then
        (Real.exp (-t * K.energy i) : ℂ) * inner ℂ (K.basis i) f else 0 := by
    funext j
    by_cases h : j = i
    · subst j
      simp [K.basis.orthonormal.norm_eq_one]
    · simp only [innerSL_apply_apply, inner_smul_right,
        K.basis.orthonormal.2 (Ne.symm h), mul_zero, ite_eq_right h]
  rw [he] at hs
  simpa using hs.tsum_eq.symm

theorem basis_hasSum_norm_sq (K : Hamiltonian H I) (f : H) :
    HasSum (fun i => ‖inner ℂ (K.basis i) f‖ ^ 2) (‖f‖ ^ 2) := by
  have hs : HasSum (fun i => (inner ℂ f (K.basis i) * inner ℂ (K.basis i) f).re)
      (inner ℂ f f).re := (K.basis.hasSum_inner_mul_inner f f).mapL Complex.reCLM
  have hp (i : I) : (inner ℂ f (K.basis i) * inner ℂ (K.basis i) f).re =
      ‖inner ℂ (K.basis i) f‖ ^ 2 := by
    calc
      _ = ‖inner ℂ f (K.basis i) * inner ℂ (K.basis i) f‖ :=
        inner_mul_symm_re_eq_norm f (K.basis i)
      _ = _ := by rw [norm_mul, norm_inner_symm f, sq]
  have hnorm : (inner ℂ f f).re = ‖f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) f
  rw [hnorm] at hs
  simpa only [hp] using hs

theorem heat_positive (K : Hamiltonian H I) (_hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) : (heat K t).IsPositive := by
  rw [heat, ite_eq_right (ne_of_gt ht), ← ContinuousLinearMap.nonneg_iff_isPositive]
  apply tsum_nonneg
  intro i
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  exact (InnerProductSpace.isPositive_rankOne_self (K.basis i)).smul_of_nonneg
    (by exact_mod_cast (Real.exp_pos (-t * K.energy i)).le)

theorem heat_compact (K : Hamiltonian H I) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) : IsCompactOperator (heat K t) := by
  rw [heat, ite_eq_right (ne_of_gt ht)]
  apply isCompactOperator_of_tendsto (heat_rankOne_summable K hK t ht).hasSum
  apply Filter.Eventually.of_forall
  intro s
  change (∑ i ∈ s, (Real.exp (-t * K.energy i) : ℂ) •
    InnerProductSpace.rankOne ℂ (K.basis i) (K.basis i)) ∈ compactOperator (RingHom.id ℂ) H H
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  change IsCompactOperator (InnerProductSpace.rankOne ℂ (K.basis i) (K.basis i))
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (K.basis i))).clm_comp
    ((1 : ℂ →L[ℂ] ℂ).smulRight (K.basis i))

theorem heat_injective (K : Hamiltonian H I) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 ≤ t) : Function.Injective (heat K t) := by
  intro f g hfg
  apply K.basis.repr.injective
  ext i
  simp only [HilbertBasis.repr_apply_apply]
  have h := congrArg (fun u => inner ℂ (K.basis i) u) hfg
  rw [heat_coefficient K hK t ht, heat_coefficient K hK t ht] at h
  exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_ne_zero (-t * K.energy i))) h

theorem HeatPositiveCompactStatement_holds (K : Hamiltonian H I) :
    HeatPositiveCompactStatement K := by
  intro hK t ht
  exact ⟨heat_positive K hK t ht, heat_compact K hK t ht, heat_injective K hK t ht.le⟩

end SFLean.Full.W.SDX017
