module

public import SFLean.Full.Thermal.Sandwich.OperatorAdapters
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators Topology

namespace SFLean.Full.W.SDX039

open SFLean.Full.Thermal.Sandwich

variable {H F AIndex BIndex : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem basis_mem_formDomain (K : Hamiltonian H AIndex) (a : AIndex) :
    K.basis a ∈ formDomain K := by
  classical
  change Summable _
  convert (hasSum_ite_eq a (|K.energy a|)).summable using 1
  funext b
  rw [orthonormal_iff_ite.mp K.basis.orthonormal]
  split_ifs <;> simp_all

theorem formPair_basis_left (K : Hamiltonian H AIndex) (a : AIndex) (f : H) :
    formPair K (K.basis a) f = (K.energy a : ℂ) * inner ℂ (K.basis a) f := by
  classical
  unfold formPair
  simp [orthonormal_iff_ite.mp K.basis.orthonormal, mul_ite, ite_mul]

theorem formPair_basis_right (K : Hamiltonian H AIndex) (f : H) (a : AIndex) :
    formPair K f (K.basis a) = (K.energy a : ℂ) * inner ℂ f (K.basis a) := by
  classical
  unfold formPair
  simp [orthonormal_iff_ite.mp K.basis.orthonormal, mul_ite, inner_conj_symm]

theorem heat_rankOne_summable (K : Hamiltonian H AIndex) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) :
    Summable (fun a => (Real.exp (-t * K.energy a) : ℂ) •
      InnerProductSpace.rankOne ℂ (K.basis a) (K.basis a)) := by
  refine (hK.2 t ht).of_norm_bounded fun a => ?_
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), InnerProductSpace.norm_rankOne,
    K.basis.orthonormal.norm_eq_one, mul_one]
  exact le_rfl

theorem heat_hasSum_apply (K : Hamiltonian H AIndex) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) (f : H) :
    HasSum (fun a => ((Real.exp (-t * K.energy a) : ℂ) *
      inner ℂ (K.basis a) f) • K.basis a) (heat K t f) := by
  simpa only [heat, ite_eq_right ht.ne', ContinuousLinearMap.apply_apply,
    smul_apply, InnerProductSpace.rankOne_apply, smul_smul] using
    (heat_rankOne_summable K hK t ht).hasSum.mapL (ContinuousLinearMap.apply ℂ H f)

theorem restriction_energy_coordinates (K : Hamiltonian H AIndex)
    (L : Hamiltonian F BIndex) (i : H →ₗᵢ[ℂ] F) (hform : FormRestriction K L i)
    (hP : FormProjectionCommutation L
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint))
    (a : AIndex) (b : BIndex) :
    (L.energy b : ℂ) * inner ℂ (L.basis b) (i (K.basis a)) =
      (K.energy a : ℂ) * inner ℂ (L.basis b) (i (K.basis a)) := by
  have hfix (f : H) :
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) (i f) = i f := by
    change i (i.toContinuousLinearMap.adjoint (i f)) = i f
    congr 1
    exact congrArg (fun T : H →L[ℂ] H => T f) i.adjoint_comp_self
  have ha := basis_mem_formDomain K a
  have hb := basis_mem_formDomain L b
  have hia := (hform.1 (K.basis a)).mp ha
  have hf : i.toContinuousLinearMap.adjoint (L.basis b) ∈ formDomain K :=
    (hform.1 _).mpr (hP.2.2.1 (L.basis b) hb)
  have hc := hP.2.2.2 (L.basis b) hb (i (K.basis a)) hia
  rw [hfix] at hc
  calc
    (L.energy b : ℂ) * inner ℂ (L.basis b) (i (K.basis a)) =
        formPair L (L.basis b) (i (K.basis a)) := (formPair_basis_left L b _).symm
    _ = formPair L (i (i.toContinuousLinearMap.adjoint (L.basis b)))
        (i (K.basis a)) := hc.symm
    _ = formPair K (i.toContinuousLinearMap.adjoint (L.basis b)) (K.basis a) :=
      (hform.2 _ hf _ ha).symm
    _ = (K.energy a : ℂ) *
        inner ℂ (i.toContinuousLinearMap.adjoint (L.basis b)) (K.basis a) :=
      formPair_basis_right K _ a
    _ = (K.energy a : ℂ) * inner ℂ (L.basis b) (i (K.basis a)) := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      rfl

theorem heat_of_energy_coordinates (K : Hamiltonian H AIndex) (hK : HeatRegular K)
    (f : H) (E : ℝ)
    (hf : ∀ a, (K.energy a : ℂ) * inner ℂ (K.basis a) f =
      (E : ℂ) * inner ℂ (K.basis a) f) (t : ℝ) (ht : 0 < t) :
    heat K t f = (Real.exp (-t * E) : ℂ) • f := by
  apply (heat_hasSum_apply K hK t ht f).unique
  convert (K.basis.hasSum_repr f).const_smul (Real.exp (-t * E) : ℂ) using 1
  funext a
  rw [K.basis.repr_apply_apply, smul_smul]
  by_cases hc : inner ℂ (K.basis a) f = 0
  · simp [hc]
  · have hE : K.energy a = E :=
      Complex.ofReal_injective (mul_right_cancel₀ hc (hf a))
    rw [hE]

theorem heat_basis (K : Hamiltonian H AIndex) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) (a : AIndex) :
    heat K t (K.basis a) = (Real.exp (-t * K.energy a) : ℂ) • K.basis a := by
  classical
  apply heat_of_energy_coordinates K hK _ (K.energy a) _ t ht
  intro b
  rw [orthonormal_iff_ite.mp K.basis.orthonormal]
  split_ifs <;> simp_all

theorem InvariantHeatRestrictionStatement_holds (K : Hamiltonian H AIndex)
    (L : Hamiltonian F BIndex) (i : H →ₗᵢ[ℂ] F) :
    SFLean.Full.Thermal.Sandwich.InvariantHeatRestrictionStatement K L i := by
  intro hK hL hform hP t ht
  by_cases ht0 : t = 0
  · subst t
    simp [heat]
    rfl
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hb (a : AIndex) : heat L t (i (K.basis a)) = i (heat K t (K.basis a)) := by
    rw [heat_of_energy_coordinates L hL _ (K.energy a)
      (restriction_energy_coordinates K L i hform hP a) t htpos,
      heat_basis K hK t htpos a, i.map_smul]
  ext f
  have hl := (K.basis.hasSum_repr f).mapL ((heat L t).comp i.toContinuousLinearMap)
  have hr := (K.basis.hasSum_repr f).mapL (i.toContinuousLinearMap.comp (heat K t))
  apply hl.unique
  convert hr using 1
  funext a
  simp only [ContinuousLinearMap.comp_apply, map_smul]
  exact congrArg (fun z => (K.basis.repr f a) • z) (hb a)

end SFLean.Full.W.SDX039
