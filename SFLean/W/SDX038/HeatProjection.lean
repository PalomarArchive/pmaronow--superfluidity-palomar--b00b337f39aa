module

public import SFLean.Full.Thermal.Sandwich.OperatorAdapters
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

@[expose] public section

/-! Form commutation in spectral coordinates implies commutation with heat evolution. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SFLean.Full.W.SDX038

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem basis_mem_formDomain (K : Hamiltonian H I) (i : I) :
    K.basis i ∈ formDomain K := by
  classical
  change Summable (fun j => |K.energy j| * ‖inner ℂ (K.basis j) (K.basis i)‖ ^ 2)
  refine (hasSum_single i ?_).summable
  intro j hj
  simp [orthonormal_iff_ite.mp K.basis.orthonormal, hj]

theorem formPair_basis_left (K : Hamiltonian H I) (i : I) (f : H) :
    formPair K (K.basis i) f = (K.energy i : ℂ) * inner ℂ (K.basis i) f := by
  classical
  unfold formPair
  rw [tsum_eq_single i]
  · simp [K.basis.orthonormal.norm_eq_one]
  · intro j hj
    simp [orthonormal_iff_ite.mp K.basis.orthonormal, hj]

theorem formPair_basis_right (K : Hamiltonian H I) (i : I) (f : H) :
    formPair K f (K.basis i) = (K.energy i : ℂ) * star (inner ℂ (K.basis i) f) := by
  classical
  unfold formPair
  rw [tsum_eq_single i]
  · simp [K.basis.orthonormal.norm_eq_one]
  · intro j hj
    simp [orthonormal_iff_ite.mp K.basis.orthonormal, hj]

theorem summable_heat_rankOne (K : Hamiltonian H I) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) :
    Summable (fun i => (Real.exp (-t * K.energy i) : ℂ) •
      InnerProductSpace.rankOne ℂ (K.basis i) (K.basis i)) := by
  refine (hK.2 t ht).of_norm_bounded ?_
  intro i
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), InnerProductSpace.norm_rankOne,
    K.basis.orthonormal.norm_eq_one, mul_one, le_refl]

theorem inner_heat (K : Hamiltonian H I) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) (i : I) (f : H) :
    inner ℂ (K.basis i) (heat K t f) =
      (Real.exp (-t * K.energy i) : ℂ) * inner ℂ (K.basis i) f := by
  classical
  have hs := summable_heat_rankOne K hK t ht
  rw [heat, ite_eq_right (ne_of_gt ht), tsum_apply hs]
  change (innerSL ℂ (K.basis i)) (∑' j, _) = _
  rw [(innerSL ℂ (K.basis i)).map_tsum (summable_apply hs f)]
  simp only [innerSL_apply_apply, smul_apply,
    InnerProductSpace.rankOne_apply, inner_smul_right]
  rw [tsum_eq_single i]
  · simp [K.basis.orthonormal.norm_eq_one]
  · intro j hj
    simp [orthonormal_iff_ite.mp K.basis.orthonormal, Ne.symm hj]

theorem heat_basis (K : Hamiltonian H I) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) (i : I) :
    heat K t (K.basis i) = (Real.exp (-t * K.energy i) : ℂ) • K.basis i := by
  classical
  have hs := summable_heat_rankOne K hK t ht
  rw [heat, ite_eq_right (ne_of_gt ht), tsum_apply hs, tsum_eq_single i]
  · simp [K.basis.orthonormal.norm_eq_one]
  · intro j hj
    simp [orthonormal_iff_ite.mp K.basis.orthonormal, hj]

theorem projection_energy_coeff (K : Hamiltonian H I) (P : H →L[ℂ] H)
    (hP : FormProjectionCommutation K P) (i j : I) :
    (K.energy j : ℂ) * inner ℂ (K.basis i) (P (K.basis j)) =
      (K.energy i : ℂ) * inner ℂ (K.basis i) (P (K.basis j)) := by
  have he := hP.2.2.2 (K.basis i) (basis_mem_formDomain K i)
    (K.basis j) (basis_mem_formDomain K j)
  rw [formPair_basis_right, formPair_basis_left] at he
  change (K.energy j : ℂ) * (starRingEnd ℂ)
    (inner ℂ (K.basis j) (P (K.basis i))) = _ at he
  rw [inner_conj_symm] at he
  have hs : inner ℂ (P (K.basis i)) (K.basis j) =
      inner ℂ (K.basis i) (P (K.basis j)) := hP.1 _ _
  rwa [hs] at he

theorem projection_heat_weight_coeff (K : Hamiltonian H I) (P : H →L[ℂ] H)
    (hP : FormProjectionCommutation K P) (t : ℝ) (i j : I) :
    (Real.exp (-t * K.energy i) : ℂ) * inner ℂ (K.basis i) (P (K.basis j)) =
      (Real.exp (-t * K.energy j) : ℂ) * inner ℂ (K.basis i) (P (K.basis j)) := by
  rcases mul_eq_mul_right_iff.mp (projection_energy_coeff K P hP i j) with he | hc
  · have he' : K.energy j = K.energy i := Complex.ofReal_inj.mp he
    rw [he']
  · simp [hc]

theorem HeatProjectionCommutationStatement_holds (K : Hamiltonian H I) :
    SFLean.Full.Thermal.Sandwich.HeatProjectionCommutationStatement K := by
  intro hK P hP t ht
  by_cases ht0 : t = 0
  · simp [heat, ht0]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr K.basis.dense_span)
  rintro _ ⟨j, rfl⟩
  apply K.basis.repr.injective
  apply lp.ext
  funext i
  simp only [K.basis.repr_apply_apply]
  simp only [mul_apply_eq_comp, heat_basis K hK t htpos,
    map_smul, inner_smul_right, inner_heat K hK t htpos]
  exact projection_heat_weight_coeff K P hP t i j

end SFLean.Full.W.SDX038
