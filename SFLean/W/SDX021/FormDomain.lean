module

public import SFLean.Full.Thermal.Sandwich.Gram

@[expose] public section

/-! Finite linear combinations in the spectral form domain. -/
noncomputable section

open scoped BigOperators

namespace SFLean.Full.W.SDX021

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

lemma formDomain_zero (K : Hamiltonian H I) : (0 : H) ∈ formDomain K := by
  simp [formDomain]

lemma formDomain_smul (K : Hamiltonian H I) {f : H}
    (hf : f ∈ formDomain K) (c : ℂ) : c • f ∈ formDomain K := by
  have h := hf.mul_left (‖c‖ ^ 2)
  simpa only [formDomain, Set.mem_ofPred_eq, inner_smul_right, norm_mul, mul_pow,
    mul_left_comm, mul_assoc] using h

lemma formDomain_add (K : Hamiltonian H I) {f g : H}
    (hf : f ∈ formDomain K) (hg : g ∈ formDomain K) : f + g ∈ formDomain K := by
  apply Summable.of_nonneg_of_le
    (fun i => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fun i => ?_) ((hf.add hg).mul_left 2)
  rw [inner_add_right]
  have h := norm_add_le (inner ℂ (K.basis i) f) (inner ℂ (K.basis i) g)
  have hsq : ‖inner ℂ (K.basis i) f + inner ℂ (K.basis i) g‖ ^ 2 ≤
      2 * (‖inner ℂ (K.basis i) f‖ ^ 2 + ‖inner ℂ (K.basis i) g‖ ^ 2) := by
    nlinarith [sq_nonneg (‖inner ℂ (K.basis i) f‖ - ‖inner ℂ (K.basis i) g‖),
      norm_nonneg (inner ℂ (K.basis i) f + inner ℂ (K.basis i) g)]
  have hm := mul_le_mul_of_nonneg_left hsq (abs_nonneg (K.energy i))
  nlinarith

def formSubmodule (K : Hamiltonian H I) : Submodule ℂ H where
  carrier := formDomain K
  zero_mem' := formDomain_zero K
  add_mem' := formDomain_add K
  smul_mem' := fun c _ hf => formDomain_smul K hf c

lemma formDomain_sum (K : Hamiltonian H I) {J : Type*} [Fintype J]
    (v : J → H) (hv : ∀ j, v j ∈ formDomain K) (c : J → ℂ) :
    (∑ j, c j • v j) ∈ formDomain K := by
  exact (formSubmodule K).sum_mem fun j _ => (formSubmodule K).smul_mem (c j) (hv j)

end SFLean.Full.W.SDX021
