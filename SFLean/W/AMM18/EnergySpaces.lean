module

public import SFLean.W.AMM18.Coordinates

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators Topology
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.AMM18

variable {H F I : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def energySpace (L : Hamiltonian F I) (i : H →ₗᵢ[ℂ] F) (r : ℝ) : Submodule ℂ H where
  carrier := {f | ∀ n, L.energy n ≠ r → inner ℂ (L.basis n) (i f) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg n hn
    simp only [map_add, inner_add_right, hf n hn, hg n hn, add_zero]
  smul_mem' := by
    intro c f hf n hn
    simp only [map_smul, inner_smul_right, hf n hn, mul_zero]

omit [CompleteSpace H] in
theorem energySpace_closed (L : Hamiltonian F I) (i : H →ₗᵢ[ℂ] F) (r : ℝ) :
    IsClosed (energySpace L i r : Set H) := by
  change IsClosed {f : H | ∀ n, L.energy n ≠ r → inner ℂ (L.basis n) (i f) = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_eq (((innerSL ℂ (L.basis n)).comp i.toContinuousLinearMap).continuous)
      continuous_const

omit [CompleteSpace H] in
theorem energySpace_orthogonal (L : Hamiltonian F I) (i : H →ₗᵢ[ℂ] F)
    {r s : ℝ} (hrs : r ≠ s) (f : energySpace L i r) (g : energySpace L i s) :
    inner ℂ (f : H) (g : H) = 0 := by
  rw [← i.inner_map_map, ← L.basis.tsum_inner_mul_inner]
  trans ∑' _ : I, (0 : ℂ)
  · apply tsum_congr
    intro n
    by_cases hn : L.energy n = r
    · rw [g.property n (fun h => hrs (hn.symm.trans h)), mul_zero]
    · rw [← inner_conj_symm (i (f : H)) (L.basis n), f.property n hn, map_zero, zero_mul]
  · exact tsum_zero

theorem adjoint_basis_mem_energySpace (L : Hamiltonian F I) (i : H →ₗᵢ[ℂ] F)
    (hP : FormProjectionCommutation L
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint)) (j : I) :
    i.toContinuousLinearMap.adjoint (L.basis j) ∈ energySpace L i (L.energy j) := by
  intro n hn
  have he := SDX038.projection_energy_coeff L
    (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) hP n j
  rcases mul_eq_mul_right_iff.mp he with he | hz
  · exact (hn (Complex.ofReal_inj.mp he).symm).elim
  · exact hz

theorem compatible_basis_exists (L : Hamiltonian F I) (i : H →ₗᵢ[ℂ] F)
    (hP : FormProjectionCommutation L
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint)) :
    ∃ (J : Type) (b : HilbertBasis J ℂ H) (e : J → ℝ),
      ∀ j n, inner ℂ (L.basis n) (i (b j)) ≠ 0 → e j = L.energy n := by
  classical
  have (r : ℝ) : CompleteSpace (energySpace L i r) :=
    (energySpace_closed L i r).completeSpace_coe
  choose S b hb using fun r : ℝ => exists_hilbertBasis ℂ (energySpace L i r)
  let v : (Σ r, S r) → H := fun j => b j.1 j.2
  have horth : OrthogonalFamily ℂ (fun r => energySpace L i r)
      (fun r => (energySpace L i r).subtypeₗᵢ) :=
    fun _ _ hrs f g => energySpace_orthogonal L i hrs f g
  have hv : Orthonormal ℂ v :=
    horth.orthonormal_sigma_orthonormal (fun r => (b r).orthonormal)
  have hbot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply bot_unique
    intro f hf
    rw [Submodule.mem_bot]
    have hzero (r : ℝ) (g : energySpace L i r) : inner ℂ f (g : H) = 0 := by
      have hz (j : S r) : inner ℂ f (b r j : H) = 0 :=
        (Submodule.span ℂ (Set.range v)).inner_left_of_mem_orthogonal
          (Submodule.subset_span ⟨⟨r, j⟩, rfl⟩) hf
      have hs := ((b r).hasSum_repr g).mapL
        ((innerSL ℂ f).comp (energySpace L i r).subtypeL)
      simpa only [ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply,
        Submodule.subtypeL_apply, hz, smul_zero, tsum_zero] using hs.tsum_eq.symm
    apply i.injective
    apply L.basis.repr.injective
    apply lp.ext
    funext n
    simp only [L.basis.repr_apply_apply, map_zero]
    change inner ℂ (L.basis n) (i.toContinuousLinearMap f) = 0
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact inner_eq_zero_symm.mpr (hzero (L.energy n)
      ⟨_, adjoint_basis_mem_energySpace L i hP n⟩)
  refine ⟨Σ r, S r, HilbertBasis.mkOfOrthogonalEqBot hv hbot, fun j => j.1, ?_⟩
  intro j n hn
  simp only [HilbertBasis.coe_mkOfOrthogonalEqBot] at hn
  by_contra he
  exact hn ((b j.1 j.2).property n (Ne.symm he))

theorem reducing_spectrum (L : Hamiltonian F I) (i : H →ₗᵢ[ℂ] F)
    (hL : HeatRegular L)
    (hP : FormProjectionCommutation L
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint)) :
    ∃ (J : Type) (_ : Countable J) (K : Hamiltonian H J),
      HeatRegular K ∧ FormRestriction K L i := by
  obtain ⟨J, b, e, he⟩ := compatible_basis_exists L i hP
  let K : Hamiltonian H J := ⟨b, e⟩
  have hR : FormRestriction K L i := restriction_of_compatible_basis K L i he
  have hK : HeatRegular K := SDX037.SubspaceHeatRegularityStatement_holds K L i hL hR
  exact ⟨J, countable_index_of_heatRegular K hK, K, hK, hR⟩

end SFLean.Full.W.AMM18
