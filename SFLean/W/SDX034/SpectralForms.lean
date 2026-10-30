module

public import SFLean.Full.Thermal.Sandwich.OperatorAdapters

@[expose] public section

/-! Spectral overlap identities transfer heat regularity through finite Hilbert sums. -/

noncomputable section

open Set
open scoped BigOperators

namespace SFLean.Full.W.SDX034

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem basis_mem_formDomain (K : Hamiltonian H I) (i : I) :
    K.basis i ∈ formDomain K := by
  classical
  have he : (fun j => |K.energy j| * ‖inner ℂ (K.basis j) (K.basis i)‖ ^ 2) =
      Pi.single i |K.energy i| := by
    funext j
    by_cases h : j = i
    · subst j
      simp [K.basis.orthonormal.norm_eq_one]
    · simp [orthonormal_iff_ite.mp K.basis.orthonormal, h]
  change Summable _
  rw [he]
  exact (hasSum_single i (by intro j hj; exact Pi.single_eq_of_ne hj _)).summable

theorem formPair_basis_left (K : Hamiltonian H I) (i : I) (f : H) :
    formPair K (K.basis i) f = (K.energy i : ℂ) * inner ℂ (K.basis i) f := by
  classical
  rw [formPair, tsum_eq_single i]
  · simp [K.basis.orthonormal.norm_eq_one]
  · intro j hj
    simp [orthonormal_iff_ite.mp K.basis.orthonormal, hj]

theorem formPair_basis_right (K : Hamiltonian H I) (i : I) (f : H) :
    formPair K f (K.basis i) =
      (K.energy i : ℂ) * star (inner ℂ (K.basis i) f) := by
  classical
  rw [formPair, tsum_eq_single i]
  · simp [K.basis.orthonormal.norm_eq_one]
  · intro j hj
    simp [orthonormal_iff_ite.mp K.basis.orthonormal, hj]

theorem zero_mem_formDomain (K : Hamiltonian H I) : (0 : H) ∈ formDomain K := by
  simp [formDomain]

theorem formPair_zero_right (K : Hamiltonian H I) (f : H) : formPair K f 0 = 0 := by
  simp [formPair]

omit [CompleteSpace H] in
theorem basis_hasSum_sq_inner (b : HilbertBasis I ℂ H) (f : H) :
    HasSum (fun i => ‖inner ℂ (b i) f‖ ^ 2) (‖f‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner f f).mapL Complex.reCLM
  convert! h using 1
  · ext i
    simp only [Complex.reCLM_apply]
    conv_rhs => rw [← inner_conj_symm f (b i), Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  · simp [← Complex.ofReal_pow]

section FiniteSum

variable {S : Type*} [Fintype S] [DecidableEq S] {F : S → Type*}
  [∀ σ, NormedAddCommGroup (F σ)] [∀ σ, InnerProductSpace ℂ (F σ)]
  [∀ σ, CompleteSpace (F σ)] {J : S → Type*}

omit [∀ σ, CompleteSpace (F σ)] in
theorem piLp_inner_single_left (σ : S) (v : F σ) (f : PiLp 2 F) :
    inner ℂ (PiLp.single 2 σ v) f = inner ℂ v (f σ) := by
  classical
  rw [PiLp.inner_apply, Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    simp [hτ]
  · simp

theorem single_basis_mem_formDomain
    (L : Hamiltonian (PiLp 2 F) I) (K : ∀ σ, Hamiltonian (F σ) (J σ))
    (hdomain : ∀ f, f ∈ formDomain L ↔ ∀ σ, f σ ∈ formDomain (K σ))
    (σ : S) (j : J σ) : PiLp.single 2 σ ((K σ).basis j) ∈ formDomain L := by
  classical
  apply (hdomain _).mpr
  intro τ
  by_cases hτ : τ = σ
  · subst τ
    simpa using basis_mem_formDomain (K σ) j
  · simpa [hτ] using zero_mem_formDomain (K τ)

/-- Agreement of the forms forces matching energies wherever the two bases overlap. -/
theorem energy_eq_of_overlap_ne_zero
    (L : Hamiltonian (PiLp 2 F) I) (K : ∀ σ, Hamiltonian (F σ) (J σ))
    (hdomain : ∀ f, f ∈ formDomain L ↔ ∀ σ, f σ ∈ formDomain (K σ))
    (hpair : ∀ f ∈ formDomain L, ∀ g ∈ formDomain L,
      formPair L f g = ∑ σ, formPair (K σ) (f σ) (g σ))
    (i : I) (σ : S) (j : J σ)
    (hne : inner ℂ ((K σ).basis j) (L.basis i σ) ≠ 0) :
    L.energy i = (K σ).energy j := by
  classical
  have he := hpair (PiLp.single 2 σ ((K σ).basis j))
    (single_basis_mem_formDomain L K hdomain σ j) (L.basis i)
    (basis_mem_formDomain L i)
  rw [formPair_basis_right, ← inner_conj_symm, piLp_inner_single_left] at he
  have hs : (∑ τ, formPair (K τ) (PiLp.single 2 σ ((K σ).basis j) τ)
      (L.basis i τ)) =
      ((K σ).energy j : ℂ) * inner ℂ ((K σ).basis j) (L.basis i σ) := by
    rw [Finset.sum_eq_single σ]
    · simp [formPair_basis_left]
    · intro τ _ hτ
      simp [hτ, formPair]
    · simp
  rw [hs] at he
  simp only [starRingEnd_apply, star_star] at he
  exact_mod_cast (mul_right_cancel₀ hne he)

omit [DecidableEq S] in
theorem exists_nonzero_sector_overlap
    (L : Hamiltonian (PiLp 2 F) I) (K : ∀ σ, Hamiltonian (F σ) (J σ)) (i : I) :
    ∃ σ, ∃ j : J σ, inner ℂ ((K σ).basis j) (L.basis i σ) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hz : L.basis i = 0 := by
    ext σ
    apply (K σ).basis.repr.injective
    ext j
    simp [(K σ).basis.repr_apply_apply, h σ j]
  have hn := L.basis.orthonormal.norm_eq_one i
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

theorem finite_sum_lower_bound
    (L : Hamiltonian (PiLp 2 F) I) (K : ∀ σ, Hamiltonian (F σ) (J σ))
    (hdomain : ∀ f, f ∈ formDomain L ↔ ∀ σ, f σ ∈ formDomain (K σ))
    (hpair : ∀ f ∈ formDomain L, ∀ g ∈ formDomain L,
      formPair L f g = ∑ σ, formPair (K σ) (f σ) (g σ))
    (hbound : ∀ σ, ∃ b : ℝ, ∀ j, b ≤ (K σ).energy j) :
    ∃ b : ℝ, ∀ i, b ≤ L.energy i := by
  classical
  choose b hb using hbound
  refine ⟨∑ σ, min (b σ) 0, ?_⟩
  intro i
  obtain ⟨σ, j, hj⟩ := exists_nonzero_sector_overlap L K i
  rw [energy_eq_of_overlap_ne_zero L K hdomain hpair i σ j hj]
  calc
    ∑ τ, min (b τ) 0 ≤ min (b σ) 0 := by
      have h := Finset.sum_le_sum_of_subset_of_nonpos
        (Finset.singleton_subset_iff.mpr (Finset.mem_univ σ))
        (fun τ _ _ => min_le_right (b τ) 0)
      simpa using h
    _ ≤ b σ := min_le_left _ _
    _ ≤ (K σ).energy j := hb σ j

theorem heat_weight_overlap
    (L : Hamiltonian (PiLp 2 F) I) (K : ∀ σ, Hamiltonian (F σ) (J σ))
    (hdomain : ∀ f, f ∈ formDomain L ↔ ∀ σ, f σ ∈ formDomain (K σ))
    (hpair : ∀ f ∈ formDomain L, ∀ g ∈ formDomain L,
      formPair L f g = ∑ σ, formPair (K σ) (f σ) (g σ))
    (t : ℝ) (i : I) (σ : S) (j : J σ) :
    Real.exp (-t * L.energy i) * ‖inner ℂ ((K σ).basis j) (L.basis i σ)‖ ^ 2 =
      Real.exp (-t * (K σ).energy j) *
        ‖inner ℂ ((K σ).basis j) (L.basis i σ)‖ ^ 2 := by
  by_cases h : inner ℂ ((K σ).basis j) (L.basis i σ) = 0
  · simp [h]
  · rw [energy_eq_of_overlap_ne_zero L K hdomain hpair i σ j h]

theorem sector_heat_overlap_hasSum
    (L : Hamiltonian (PiLp 2 F) I) (K : ∀ σ, Hamiltonian (F σ) (J σ))
    (hdomain : ∀ f, f ∈ formDomain L ↔ ∀ σ, f σ ∈ formDomain (K σ))
    (hpair : ∀ f ∈ formDomain L, ∀ g ∈ formDomain L,
      formPair L f g = ∑ σ, formPair (K σ) (f σ) (g σ))
    (t : ℝ) (i : I) (σ : S) :
    HasSum (fun j => Real.exp (-t * (K σ).energy j) *
      ‖inner ℂ ((K σ).basis j) (L.basis i σ)‖ ^ 2)
      (Real.exp (-t * L.energy i) * ‖L.basis i σ‖ ^ 2) := by
  convert! (basis_hasSum_sq_inner (K σ).basis (L.basis i σ)).mul_left
    (Real.exp (-t * L.energy i)) using 1
  funext j
  exact (heat_weight_overlap L K hdomain hpair t i σ j).symm

theorem heat_weight_eq_sector_overlap
    (L : Hamiltonian (PiLp 2 F) I) (K : ∀ σ, Hamiltonian (F σ) (J σ))
    (hdomain : ∀ f, f ∈ formDomain L ↔ ∀ σ, f σ ∈ formDomain (K σ))
    (hpair : ∀ f ∈ formDomain L, ∀ g ∈ formDomain L,
      formPair L f g = ∑ σ, formPair (K σ) (f σ) (g σ))
    (t : ℝ) (i : I) :
    Real.exp (-t * L.energy i) = ∑ σ, ∑' j,
      Real.exp (-t * (K σ).energy j) *
        ‖inner ℂ ((K σ).basis j) (L.basis i σ)‖ ^ 2 := by
  calc
    Real.exp (-t * L.energy i) =
        Real.exp (-t * L.energy i) * ∑ σ, ‖L.basis i σ‖ ^ 2 := by
      rw [← PiLp.norm_sq_eq_of_L2, L.basis.orthonormal.norm_eq_one]
      simp
    _ = ∑ σ, Real.exp (-t * L.energy i) * ‖L.basis i σ‖ ^ 2 := Finset.mul_sum ..
    _ = _ := Finset.sum_congr rfl fun σ _ =>
      (sector_heat_overlap_hasSum L K hdomain hpair t i σ).tsum_eq.symm

theorem sector_overlap_sum_le_one
    (L : Hamiltonian (PiLp 2 F) I) (K : ∀ σ, Hamiltonian (F σ) (J σ))
    (s : Finset I) (σ : S) (j : J σ) :
    ∑ i ∈ s, ‖inner ℂ ((K σ).basis j) (L.basis i σ)‖ ^ 2 ≤ 1 := by
  classical
  have he (i : I) : ‖inner ℂ (L.basis i) (PiLp.single 2 σ ((K σ).basis j))‖ =
      ‖inner ℂ ((K σ).basis j) (L.basis i σ)‖ := by
    rw [norm_inner_symm, piLp_inner_single_left]
  simpa only [he, PiLp.norm_single, (K σ).basis.orthonormal.norm_eq_one, one_pow] using
    L.basis.orthonormal.sum_inner_products_le (PiLp.single 2 σ ((K σ).basis j)) (s := s)

/-- Bessel bounds every finite heat sum by the sum of the sector heat traces. -/
theorem finite_sum_heat_summable
    (L : Hamiltonian (PiLp 2 F) I) (K : ∀ σ, Hamiltonian (F σ) (J σ))
    (hdomain : ∀ f, f ∈ formDomain L ↔ ∀ σ, f σ ∈ formDomain (K σ))
    (hpair : ∀ f ∈ formDomain L, ∀ g ∈ formDomain L,
      formPair L f g = ∑ σ, formPair (K σ) (f σ) (g σ))
    (t : ℝ) (hheat : ∀ σ, Summable (fun j => Real.exp (-t * (K σ).energy j))) :
    Summable (fun i => Real.exp (-t * L.energy i)) := by
  classical
  apply summable_of_sum_le (fun _ => (Real.exp_pos _).le)
    (c := ∑ σ, heatTrace (K σ) t)
  intro s
  have hs (σ : S) (i : I) : Summable (fun j => Real.exp (-t * (K σ).energy j) *
      ‖inner ℂ ((K σ).basis j) (L.basis i σ)‖ ^ 2) :=
    (sector_heat_overlap_hasSum L K hdomain hpair t i σ).summable
  calc
    ∑ i ∈ s, Real.exp (-t * L.energy i) = ∑ i ∈ s, ∑ σ, ∑' j,
        Real.exp (-t * (K σ).energy j) *
          ‖inner ℂ ((K σ).basis j) (L.basis i σ)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact heat_weight_eq_sector_overlap L K hdomain hpair t i
    _ = ∑ σ, ∑' j, ∑ i ∈ s, Real.exp (-t * (K σ).energy j) *
        ‖inner ℂ ((K σ).basis j) (L.basis i σ)‖ ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      exact (Summable.tsum_finsetSum (fun i _ => hs σ i)).symm
    _ ≤ ∑ σ, heatTrace (K σ) t := by
      apply Finset.sum_le_sum
      intro σ _
      apply Summable.tsum_le_tsum _ (summable_sum (fun i _ => hs σ i)) (hheat σ)
      intro j
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        (sector_overlap_sum_le_one L K s σ j)

theorem finite_sum_heatRegular
    (L : Hamiltonian (PiLp 2 F) I) (K : ∀ σ, Hamiltonian (F σ) (J σ))
    (hdomain : ∀ f, f ∈ formDomain L ↔ ∀ σ, f σ ∈ formDomain (K σ))
    (hpair : ∀ f ∈ formDomain L, ∀ g ∈ formDomain L,
      formPair L f g = ∑ σ, formPair (K σ) (f σ) (g σ))
    (hregular : ∀ σ, HeatRegular (K σ)) : HeatRegular L := by
  refine ⟨finite_sum_lower_bound L K hdomain hpair (fun σ => (hregular σ).1), ?_⟩
  intro t ht
  exact finite_sum_heat_summable L K hdomain hpair t (fun σ => (hregular σ).2 t ht)

end FiniteSum

theorem FiniteColorHeatRegularStatement_holds
    {X : Type*} [MeasurableSpace X] {N C : ℕ} (B : ColorGeometry X N C)
    {J : Assignment N C → Type*}
    (L : Hamiltonian (ColoredLabelled B) (Σ σ, J σ))
    (K : ∀ σ, Hamiltonian (MeasureTheory.Lp ℂ 2
      (B.law.restrict (colorAllowed B σ))) (J σ)) :
    SFLean.Full.Thermal.Sandwich.FiniteColorHeatRegularStatement B L K := by
  classical
  intro hsector hregular
  exact finite_sum_heatRegular L K hsector.1 hsector.2 hregular

end SFLean.Full.W.SDX034
