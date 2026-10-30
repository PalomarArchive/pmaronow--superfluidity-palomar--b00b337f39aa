module

public import SFLean.Full.Thermal.Sandwich.OperatorAdapters

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators Topology

namespace SFLean.Full.W.SDX036

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem basis_mem_formDomain (K : Hamiltonian H I) (i : I) :
    K.basis i ∈ formDomain K := by
  classical
  change Summable (fun j => |K.energy j| * ‖inner ℂ (K.basis j) (K.basis i)‖ ^ 2)
  convert (hasSum_ite_eq i (|K.energy i|)).summable using 1
  funext j
  by_cases hji : j = i
  · subst j
    simp [K.basis.orthonormal.norm_eq_one]
  · simp [orthonormal_iff_ite.mp K.basis.orthonormal, hji]

theorem zero_mem_formDomain (K : Hamiltonian H I) :
    (0 : H) ∈ formDomain K := by
  simp [formDomain]

theorem formPair_basis_left (K : Hamiltonian H I) (i : I) (f : H) :
    formPair K (K.basis i) f = (K.energy i : ℂ) * inner ℂ (K.basis i) f := by
  classical
  simp [formPair, orthonormal_iff_ite.mp K.basis.orthonormal]

theorem formPair_basis_right (K : Hamiltonian H I) (i : I) (f : H) :
    formPair K f (K.basis i) = (K.energy i : ℂ) * inner ℂ f (K.basis i) := by
  classical
  simp [formPair, orthonormal_iff_ite.mp K.basis.orthonormal,
    inner_conj_symm]

theorem heat_series_summable (K : Hamiltonian H I) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) :
    Summable (fun i => (Real.exp (-t * K.energy i) : ℂ) •
      InnerProductSpace.rankOne ℂ (K.basis i) (K.basis i)) := by
  refine (hK.2 t ht).of_norm_bounded fun i => ?_
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), InnerProductSpace.norm_rankOne,
    K.basis.orthonormal.norm_eq_one, mul_one]
  exact le_rfl

theorem heat_hasSum (K : Hamiltonian H I) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) (f : H) :
    HasSum (fun i => ((Real.exp (-t * K.energy i) : ℂ) *
      inner ℂ (K.basis i) f) • K.basis i) (heat K t f) := by
  simpa only [heat, ite_eq_right ht.ne', ContinuousLinearMap.apply_apply,
    smul_apply, InnerProductSpace.rankOne_apply, smul_smul] using
    (heat_series_summable K hK t ht).hasSum.mapL
      (ContinuousLinearMap.apply ℂ H f)

theorem heat_basis (K : Hamiltonian H I) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) (i : I) :
    heat K t (K.basis i) = (Real.exp (-t * K.energy i) : ℂ) • K.basis i := by
  classical
  apply (heat_hasSum K hK t ht (K.basis i)).unique
  convert hasSum_ite_eq i ((Real.exp (-t * K.energy i) : ℂ) • K.basis i) using 1
  funext j
  rw [orthonormal_iff_ite.mp K.basis.orthonormal]
  by_cases hji : j = i
  · subst j
    simp
  · simp [hji]

theorem heat_inner (K : Hamiltonian H I) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) (f : H) (i : I) :
    inner ℂ (K.basis i) (heat K t f) =
      (Real.exp (-t * K.energy i) : ℂ) * inner ℂ (K.basis i) f := by
  classical
  have hs := (heat_hasSum K hK t ht f).mapL (innerSL ℂ (K.basis i))
  simpa [inner_smul_right, orthonormal_iff_ite.mp K.basis.orthonormal] using
    hs.tsum_eq.symm

theorem heat_eigenvector (K : Hamiltonian H I) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) (f : H) (E : ℝ)
    (hcoeff : ∀ i, K.energy i ≠ E → inner ℂ (K.basis i) f = 0) :
    heat K t f = (Real.exp (-t * E) : ℂ) • f := by
  apply K.basis.repr.injective
  apply lp.ext
  funext i
  simp only [K.basis.repr_apply_apply, heat_inner K hK t ht, inner_smul_right]
  by_cases hi : K.energy i = E
  · rw [hi]
  · rw [hcoeff i hi, mul_zero, mul_zero]

section Intertwining

variable {F J : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

theorem heat_intertwining (L : Hamiltonian H I) (K : Hamiltonian F J)
    (hL : HeatRegular L) (hK : HeatRegular K) (T : H →L[ℂ] F)
    (hcoeff : ∀ i j, K.energy j ≠ L.energy i →
      inner ℂ (K.basis j) (T (L.basis i)) = 0)
    (t : ℝ) (ht : 0 < t) :
    T.comp (heat L t) = (heat K t).comp T := by
  apply ContinuousLinearMap.ext_on (s := Set.range L.basis)
    ((Submodule.dense_iff_topologicalClosure_eq_top).mpr L.basis.dense_span)
  rintro _ ⟨i, rfl⟩
  change T (heat L t (L.basis i)) = heat K t (T (L.basis i))
  rw [heat_basis L hL t ht, map_smul,
    heat_eigenvector K hK t ht (T (L.basis i)) (L.energy i) (hcoeff i)]

end Intertwining

end SFLean.Full.W.SDX036
