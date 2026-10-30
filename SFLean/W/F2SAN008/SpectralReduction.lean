module

public import SFLean.Full.Fix2.SAND.Paths

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators ENNReal Topology

namespace SFLean.Full.W.F2SAN008

open SFLean.Full.Fix2.SAND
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

theorem formPair_basis_self (K : Hamiltonian H I) (i : I) :
    formPair K (K.basis i) (K.basis i) = (K.energy i : ℂ) := by
  classical
  simp [formPair, orthonormal_iff_ite.mp K.basis.orthonormal]

theorem heat_rankOne_summable (K : Hamiltonian H I) (hK : HeatRegular K)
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
    (heat_rankOne_summable K hK t ht).hasSum.mapL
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

theorem operator_eq_heat_of_basis_action (K : Hamiltonian H I) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) (T : H →L[ℂ] H)
    (hT : ∀ i, T (K.basis i) = (Real.exp (-t * K.energy i) : ℂ) • K.basis i) :
    T = heat K t := by
  apply ContinuousLinearMap.ext_on (s := Set.range K.basis)
    ((Submodule.dense_iff_topologicalClosure_eq_top).mpr K.basis.dense_span)
  rintro _ ⟨i, rfl⟩
  exact (hT i).trans (heat_basis K hK t ht i).symm

theorem kernelRepresents_heat_of_basis_action {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (K : Hamiltonian (Lp ℂ 2 μ) I) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (k : Y → Y → ℝ)
    (hk : RealKernelRepresents μ T k)
    (hT : ∀ i, T (K.basis i) = (Real.exp (-t * K.energy i) : ℂ) • K.basis i) :
    RealKernelRepresents μ (heat K t) k := by
  rw [← operator_eq_heat_of_basis_action K hK t ht T hT]
  exact hk

theorem linked_basis_energy (P : PathJob)
    {J : Assignment P.q.N (P.nstar + 1) → Type}
    (K : ∀ σ, Hamiltonian (SectorSpace P.geometry σ) (J σ))
    (grad : ∀ σ, SectorSpace P.geometry σ → (Fin P.q.N × Fin 3) → SectorSpace P.geometry σ)
    (hgrad : SectorHamiltonianIdentificationStatement P.geometry 3
      (sectorSmoothCore P.geometry (pathCharts P)) K grad)
    (σ : Assignment P.q.N (P.nstar + 1)) (j : J σ) :
    (K σ).energy j =
      (∑ i, kineticCoefficient 3 σ i * ∑ c, ‖grad σ ((K σ).basis j) (i,c)‖ ^ 2) +
        sectorGap P.geometry σ := by
  have hm := basis_mem_formDomain (K σ) j
  have he := (hgrad σ).2.2 ((K σ).basis j) hm ((K σ).basis j) hm
  rw [formPair_basis_self] at he
  simpa [sectorKineticPair, Complex.mul_re, inner_self_eq_norm_sq_to_K,
    ← Complex.ofReal_pow, (K σ).basis.orthonormal.norm_eq_one] using congrArg Complex.re he

theorem linked_basis_weak_equation (P : PathJob)
    {J : Assignment P.q.N (P.nstar + 1) → Type}
    (K : ∀ σ, Hamiltonian (SectorSpace P.geometry σ) (J σ))
    (grad : ∀ σ, SectorSpace P.geometry σ → (Fin P.q.N × Fin 3) → SectorSpace P.geometry σ)
    (hgrad : SectorHamiltonianIdentificationStatement P.geometry 3
      (sectorSmoothCore P.geometry (pathCharts P)) K grad)
    (σ : Assignment P.q.N (P.nstar + 1)) (j : J σ)
    (f : SectorSpace P.geometry σ) (hf : f ∈ formDomain (K σ)) :
    sectorKineticPair P.geometry 3 σ (grad σ) f ((K σ).basis j) =
      ((K σ).energy j : ℂ) * inner ℂ f ((K σ).basis j) := by
  classical
  rw [← (hgrad σ).2.2 f hf ((K σ).basis j) (basis_mem_formDomain (K σ) j)]
  simp [formPair, orthonormal_iff_ite.mp (K σ).basis.orthonormal, inner_conj_symm]

theorem linked_energy_ge_gap (P : PathJob)
    {J : Assignment P.q.N (P.nstar + 1) → Type}
    (K : ∀ σ, Hamiltonian (SectorSpace P.geometry σ) (J σ))
    (hlinked : PathDirichletLinked P K)
    (σ : Assignment P.q.N (P.nstar + 1)) (j : J σ) :
    sectorGap P.geometry σ ≤ (K σ).energy j := by
  obtain ⟨grad, hgrad⟩ := hlinked.2
  rw [linked_basis_energy P K grad hgrad σ j]
  apply le_add_of_nonneg_left
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg
  · cases h : σ i <;> simp [kineticCoefficient, h]
  · exact Finset.sum_nonneg fun c _ => sq_nonneg ‖grad σ ((K σ).basis j) (i,c)‖

end SFLean.Full.W.F2SAN008
