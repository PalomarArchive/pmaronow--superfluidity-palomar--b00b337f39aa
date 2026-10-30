module

public import SFLean.W.SDX016.Stability

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped BigOperators Topology

namespace SFLean.Full.W.SDX016

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem heatRegular_countable (K : Hamiltonian H I) (hK : HeatRegular K) :
    Countable I := by
  have hs := (hK.2 1 (by norm_num)).countable_support
  have he : Function.support (fun i => Real.exp (-1 * K.energy i)) = univ := by
    ext i
    simp [Function.mem_support, ne_of_gt (Real.exp_pos _)]
  rw [he] at hs
  exact countable_univ_iff.mp hs

theorem heatRegular_finite_sublevel (K : Hamiltonian H I) (hK : HeatRegular K)
    (R : ℝ) : {i | K.energy i ≤ R}.Finite := by
  have hz := (hK.2 1 (by norm_num)).tendsto_cofinite_zero
  have he : ∀ᶠ i in cofinite, Real.exp (-1 * K.energy i) < Real.exp (-R) :=
    hz.eventually (gt_mem_nhds (Real.exp_pos (-R)))
  have hl : ∀ᶠ i in cofinite, R < K.energy i := by
    filter_upwards [he] with i hi
    have h := Real.exp_lt_exp.mp hi
    linarith
  simpa using eventually_cofinite.mp hl

theorem heatRegular_energy_tendsto (K : Hamiltonian H I) (hK : HeatRegular K) :
    Tendsto K.energy cofinite atTop := by
  apply tendsto_atTop.mpr
  intro R
  apply eventually_cofinite.mpr
  exact (heatRegular_finite_sublevel K hK R).subset (fun i hi => (not_le.mp hi).le)

theorem basis_mem_formDomain (K : Hamiltonian H I) (i : I) :
    K.basis i ∈ formDomain K := by
  classical
  have hon := orthonormal_iff_ite.mp K.basis.orthonormal
  change Summable (fun j => |K.energy j| * ‖inner ℂ (K.basis j) (K.basis i)‖ ^ 2)
  apply (hasSum_ite_eq i (|K.energy i| : ℝ)).summable.congr
  intro j
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl, hon, ite_eq_left rfl, norm_one, one_pow, mul_one]
  · simp only [hon, ite_eq_right hj, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]

theorem formDomain_add (K : Hamiltonian H I) (f g : H)
    (hf : f ∈ formDomain K) (hg : g ∈ formDomain K) : f + g ∈ formDomain K := by
  change Summable (fun i => |K.energy i| * ‖inner ℂ (K.basis i) f‖ ^ 2) at hf
  change Summable (fun i => |K.energy i| * ‖inner ℂ (K.basis i) g‖ ^ 2) at hg
  change Summable (fun i => |K.energy i| * ‖inner ℂ (K.basis i) (f + g)‖ ^ 2)
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    _ ((hf.add hg).mul_left 2)
  intro i
  rw [inner_add_right]
  have hn := norm_add_le (inner ℂ (K.basis i) f) (inner ℂ (K.basis i) g)
  have hs := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hn
  have ht := mul_nonneg (abs_nonneg (K.energy i))
    (sq_nonneg (‖inner ℂ (K.basis i) f‖ - ‖inner ℂ (K.basis i) g‖))
  have hu := mul_le_mul_of_nonneg_left hs (abs_nonneg (K.energy i))
  nlinarith

theorem formDomain_smul (K : Hamiltonian H I) (z : ℂ) (f : H)
    (hf : f ∈ formDomain K) : z • f ∈ formDomain K := by
  change Summable (fun i => |K.energy i| * ‖inner ℂ (K.basis i) f‖ ^ 2) at hf
  simpa [formDomain, inner_smul_right, norm_mul, mul_pow, mul_comm, mul_left_comm,
    mul_assoc] using hf.mul_left (‖z‖ ^ 2)

def spectralFormSubmodule (K : Hamiltonian H I) : Submodule ℂ H where
  carrier := formDomain K
  zero_mem' := by simp [formDomain]
  add_mem' := formDomain_add K _ _
  smul_mem' := formDomain_smul K

theorem formDomain_dense (K : Hamiltonian H I) : Dense (formDomain K) := by
  have hspan : Submodule.span ℂ (range K.basis) ≤ spectralFormSubmodule K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact basis_mem_formDomain K i
  have htop : (spectralFormSubmodule K).topologicalClosure = ⊤ := by
    apply le_antisymm le_top
    rw [← K.basis.dense_span]
    exact Submodule.topologicalClosure_mono hspan
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr htop

theorem formValue_hasSum (K : Hamiltonian H I) (f : H) (hf : f ∈ formDomain K) :
    HasSum (fun i => K.energy i * ‖inner ℂ (K.basis i) f‖ ^ 2) (formValue K f) := by
  have h := Complex.hasSum_re (formPair_summable K f f hf hf).hasSum
  change HasSum _ (formValue K f) at h
  apply h.congr_fun
  intro i
  rw [mul_assoc, Complex.star_def, Complex.conj_mul']
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem formValue_lower_bound (K : Hamiltonian H I) (B : ℝ)
    (hB : ∀ i, B ≤ K.energy i) (f : H) (hf : f ∈ formDomain K) :
    B * ‖f‖ ^ 2 ≤ formValue K f := by
  have hl := (coefficients_hasSum K.basis f).mul_left B
  have hr := formValue_hasSum K f hf
  exact hasSum_le (fun i => mul_le_mul_of_nonneg_right (hB i) (sq_nonneg _)) hl hr

theorem perturbed_form_lower_bound (K : Hamiltonian H I) (B : ℝ)
    (hB : ∀ i, B ≤ K.energy i) (F : H →L[ℂ] H)
    (f : H) (hf : f ∈ formDomain K) :
    (B - ‖F‖) * ‖f‖ ^ 2 ≤ formValue K f - (inner ℂ f (F f)).re := by
  have h := formValue_lower_bound K B hB f hf
  have hp : (inner ℂ f (F f)).re ≤ ‖F‖ * ‖f‖ ^ 2 := by
    calc
      (inner ℂ f (F f)).re ≤ ‖inner ℂ f (F f)‖ := Complex.re_le_norm _
      _ ≤ ‖f‖ * ‖F f‖ := norm_inner_le_norm _ _
      _ ≤ ‖f‖ * (‖F‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (F.le_opNorm f) (norm_nonneg _)
      _ = _ := by ring
  nlinarith

end SFLean.Full.W.SDX016
