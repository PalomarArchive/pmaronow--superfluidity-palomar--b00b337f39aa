module

public import SFLean.Full.Contrib.AMM.OperatorLeaves
public import SFLean.W.SDX034.SpectralForms
public import SFLean.W.SDX037.HeatRegularity
public import SFLean.W.SDX038.HeatProjection

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators Topology
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.AMM18

variable {H F I J : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace H] in
theorem weighted_coordinates (b : HilbertBasis I ℂ H) (c : I → ℂ)
    (hc : Summable (fun n => ‖c n‖ ^ 2)) :
    ∃ g : H, ∀ n, inner ℂ (b n) g = c n := by
  let z : lp (fun _ : I => ℂ) 2 :=
    ⟨c, by change Memℓp c 2; simpa [Memℓp] using hc⟩
  refine ⟨b.repr.symm z, fun n => ?_⟩
  rw [← b.repr_apply_apply, b.repr.apply_symm_apply]

theorem compatible_weighted_coordinates (K : Hamiltonian H I) (L : Hamiltonian F J)
    (T : H →L[ℂ] F)
    (hT : ∀ n j, inner ℂ (L.basis j) (T (K.basis n)) ≠ 0 →
      K.energy n = L.energy j)
    (w : ℝ → ℂ) (f g : H)
    (hg : ∀ n, inner ℂ (K.basis n) g = w (K.energy n) * inner ℂ (K.basis n) f) :
    ∀ j, inner ℂ (L.basis j) (T g) = w (L.energy j) * inner ℂ (L.basis j) (T f) := by
  intro j
  have hs := (K.basis.hasSum_repr g).mapL ((innerSL ℂ (L.basis j)).comp T)
  have ht := ((K.basis.hasSum_repr f).mapL
    ((innerSL ℂ (L.basis j)).comp T)).const_smul (w (L.energy j))
  simp only [ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply,
    K.basis.repr_apply_apply, smul_eq_mul] at hs ht
  apply hs.unique
  convert ht using 1
  funext n
  simp only [hg]
  by_cases hc : inner ℂ (L.basis j) (T (K.basis n)) = 0
  · simp [hc]
  · rw [hT n j hc]
    ring

theorem compatible_adjoint (K : Hamiltonian H I) (L : Hamiltonian F J)
    (T : H →L[ℂ] F)
    (hT : ∀ n j, inner ℂ (L.basis j) (T (K.basis n)) ≠ 0 →
      K.energy n = L.energy j) :
    ∀ j n, inner ℂ (K.basis n) (T.adjoint (L.basis j)) ≠ 0 →
      L.energy j = K.energy n := by
  intro j n hn
  apply (hT n j _).symm
  intro hz
  apply hn
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, hz, map_zero]

theorem root_coordinates (K : Hamiltonian H I) (v : ℝ → ℝ)
    (hv : ∀ r, 0 ≤ v r ∧ v r ≤ |r|) {f : H} (hf : f ∈ formDomain K) :
    ∃ g : H, ∀ n, inner ℂ (K.basis n) g =
      (Real.sqrt (v (K.energy n)) : ℂ) * inner ℂ (K.basis n) f := by
  apply weighted_coordinates
  have hs : Summable (fun n => v (K.energy n) * ‖inner ℂ (K.basis n) f‖ ^ 2) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (hv _).1 (sq_nonneg _))
      (fun n => mul_le_mul_of_nonneg_right (hv _).2 (sq_nonneg _)) hf
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hv _).1] using hs

theorem compatible_formDomain (K : Hamiltonian H I) (L : Hamiltonian F J)
    (T : H →L[ℂ] F)
    (hT : ∀ n j, inner ℂ (L.basis j) (T (K.basis n)) ≠ 0 →
      K.energy n = L.energy j) {f : H} (hf : f ∈ formDomain K) :
    T f ∈ formDomain L := by
  obtain ⟨g, hg⟩ := root_coordinates K abs (fun r => ⟨abs_nonneg r, le_rfl⟩) hf
  have hc := compatible_weighted_coordinates K L T hT
    (fun r => (Real.sqrt |r| : ℂ)) f g hg
  have hs := (SDX034.basis_hasSum_sq_inner L.basis (T g)).summable
  simp only [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (abs_nonneg _)] at hs
  exact hs

theorem root_pair (K : Hamiltonian H I) (v : ℝ → ℝ) (hv : ∀ r, 0 ≤ v r)
    (f g xf xg : H)
    (hf : ∀ n, inner ℂ (K.basis n) xf =
      (Real.sqrt (v (K.energy n)) : ℂ) * inner ℂ (K.basis n) f)
    (hg : ∀ n, inner ℂ (K.basis n) xg =
      (Real.sqrt (v (K.energy n)) : ℂ) * inner ℂ (K.basis n) g) :
    HasSum (fun n => (v (K.energy n) : ℂ) *
      star (inner ℂ (K.basis n) f) * inner ℂ (K.basis n) g) (inner ℂ xf xg) := by
  convert K.basis.hasSum_inner_mul_inner xf xg using 1
  funext n
  rw [← inner_conj_symm xf (K.basis n), hf, hg]
  rw [map_mul, Complex.conj_ofReal]
  change (v (K.energy n) : ℂ) * star (inner ℂ (K.basis n) f) *
    inner ℂ (K.basis n) g = (Real.sqrt (v (K.energy n)) : ℂ) *
      star (inner ℂ (K.basis n) f) *
        ((Real.sqrt (v (K.energy n)) : ℂ) * inner ℂ (K.basis n) g)
  have hsq : (Real.sqrt (v (K.energy n)) : ℂ) ^ 2 = (v (K.energy n) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hv _)]
  linear_combination -(star (inner ℂ (K.basis n) f) * inner ℂ (K.basis n) g) * hsq

theorem split_root_pair (K : Hamiltonian H I) (f g pf pg nf ng : H)
    (hpf : ∀ n, inner ℂ (K.basis n) pf =
      (Real.sqrt (max (K.energy n) 0) : ℂ) * inner ℂ (K.basis n) f)
    (hpg : ∀ n, inner ℂ (K.basis n) pg =
      (Real.sqrt (max (K.energy n) 0) : ℂ) * inner ℂ (K.basis n) g)
    (hnf : ∀ n, inner ℂ (K.basis n) nf =
      (Real.sqrt (max (-K.energy n) 0) : ℂ) * inner ℂ (K.basis n) f)
    (hng : ∀ n, inner ℂ (K.basis n) ng =
      (Real.sqrt (max (-K.energy n) 0) : ℂ) * inner ℂ (K.basis n) g) :
    formPair K f g = inner ℂ pf pg - inner ℂ nf ng := by
  have hp := root_pair K (fun r => max r 0) (fun _ => le_max_right _ _)
    f g pf pg hpf hpg
  have hn := root_pair K (fun r => max (-r) 0) (fun _ => le_max_right _ _)
    f g nf ng hnf hng
  rw [← (hp.sub hn).tsum_eq]
  unfold formPair
  apply tsum_congr
  intro n
  rw [← sub_mul, ← sub_mul, ← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self]

theorem compatible_formPair (K : Hamiltonian H I) (L : Hamiltonian F J)
    (i : H →ₗᵢ[ℂ] F)
    (hi : ∀ n j, inner ℂ (L.basis j) (i (K.basis n)) ≠ 0 →
      K.energy n = L.energy j)
    {f g : H} (hf : f ∈ formDomain K) (hg : g ∈ formDomain K) :
    formPair K f g = formPair L (i f) (i g) := by
  have hp : ∀ r : ℝ, 0 ≤ max r 0 ∧ max r 0 ≤ |r| := fun r =>
    ⟨le_max_right _ _, max_le (le_abs_self r) (abs_nonneg r)⟩
  have hn : ∀ r : ℝ, 0 ≤ max (-r) 0 ∧ max (-r) 0 ≤ |r| := fun r =>
    ⟨le_max_right _ _, max_le (neg_le_abs r) (abs_nonneg r)⟩
  obtain ⟨pf, hpf⟩ := root_coordinates K (fun r => max r 0) hp hf
  obtain ⟨pg, hpg⟩ := root_coordinates K (fun r => max r 0) hp hg
  obtain ⟨nf, hnf⟩ := root_coordinates K (fun r => max (-r) 0) hn hf
  obtain ⟨ng, hng⟩ := root_coordinates K (fun r => max (-r) 0) hn hg
  have hpf' := compatible_weighted_coordinates K L i.toContinuousLinearMap hi
    (fun r => (Real.sqrt (max r 0) : ℂ)) f pf hpf
  have hpg' := compatible_weighted_coordinates K L i.toContinuousLinearMap hi
    (fun r => (Real.sqrt (max r 0) : ℂ)) g pg hpg
  have hnf' := compatible_weighted_coordinates K L i.toContinuousLinearMap hi
    (fun r => (Real.sqrt (max (-r) 0) : ℂ)) f nf hnf
  have hng' := compatible_weighted_coordinates K L i.toContinuousLinearMap hi
    (fun r => (Real.sqrt (max (-r) 0) : ℂ)) g ng hng
  rw [split_root_pair K f g pf pg nf ng hpf hpg hnf hng,
    split_root_pair L (i f) (i g) (i pf) (i pg) (i nf) (i ng) hpf' hpg' hnf' hng',
    i.inner_map_map, i.inner_map_map]

theorem restriction_of_compatible_basis (K : Hamiltonian H I) (L : Hamiltonian F J)
    (i : H →ₗᵢ[ℂ] F)
    (hi : ∀ n j, inner ℂ (L.basis j) (i (K.basis n)) ≠ 0 →
      K.energy n = L.energy j) : FormRestriction K L i := by
  refine ⟨fun f => ⟨compatible_formDomain K L i.toContinuousLinearMap hi, ?_⟩,
    fun _ hf _ hg => compatible_formPair K L i hi hf hg⟩
  intro hf
  have hd := compatible_formDomain L K i.toContinuousLinearMap.adjoint
    (compatible_adjoint K L i.toContinuousLinearMap hi) hf
  have hid : i.toContinuousLinearMap.adjoint (i f) = f :=
    congrArg (fun T : H →L[ℂ] H => T f) i.adjoint_comp_self
  rwa [hid] at hd

theorem countable_index_of_heatRegular (K : Hamiltonian H I) (hK : HeatRegular K) :
    Countable I := by
  have hc := (hK.2 1 zero_lt_one).countable_support
  have hs : Function.support (fun n => Real.exp (-1 * K.energy n)) = Set.univ := by
    ext n
    simp [Real.exp_ne_zero]
  rw [hs] at hc
  exact Set.countable_univ_iff.mp hc

end SFLean.Full.W.AMM18
