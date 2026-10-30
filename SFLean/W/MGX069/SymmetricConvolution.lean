module

public import SFLean.Full.Magnetic.KernelNodes
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX069

open SFLean.Full.Defs SFLean.Full.Magnetic

theorem permuted_mem {p : Problem} (hp : PermutationInvariant p)
    (σ : Equiv.Perm (Fin p.N)) {X : State p} (hX : X ∈ p.domain) :
    (fun i => X (σ i)) ∈ p.domain :=
  (hp.1 σ X).mp hX

theorem kernel_permute_right {p : Problem} (hp : Valid p)
    (hpi : PermutationInvariant p) (hperm : N17PermutationStatement)
    (β : Duration) (σ : Equiv.Perm (Fin p.N)) (X Y : State p)
    (hX : X ∈ p.domain) (hY : Y ∈ p.domain) :
    kernel p β X (fun i => Y (σ i)) =
      kernel p β (fun i => X (σ.symm i)) Y := by
  have h := hperm p hp hpi β σ (fun i => X (σ.symm i)) Y
    (permuted_mem hpi σ.symm hX) hY
  simpa only [Equiv.symm_apply_apply] using h

theorem symKernel_permute_left {p : Problem} (hp : Valid p)
    (hpi : PermutationInvariant p) (hperm : N17PermutationStatement)
    (β : Duration) (σ : Equiv.Perm (Fin p.N)) (X Y : State p)
    (hX : X ∈ p.domain) (hY : Y ∈ p.domain) :
    symKernel p β (fun i => X (σ i)) Y = symKernel p β X Y := by
  classical
  unfold symKernel
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight σ.symm) _ _ ?_
  intro τ
  change kernel p β (fun i => X (σ i)) (fun i => Y (τ i)) =
    kernel p β X (fun i => Y ((τ * σ.symm) i))
  have h := hperm p hp hpi β σ X (fun i => Y ((τ * σ.symm) i))
    hX (permuted_mem hpi (τ * σ.symm) hY)
  simpa only [Equiv.Perm.mul_apply, Equiv.symm_apply_apply] using h

theorem kernel_symKernel_convolution {p : Problem}
    (hpi : PermutationInvariant p) (s t : Duration) (X Y : State p)
    (hY : Y ∈ p.domain)
    (hconv : ∀ V ∈ p.domain,
      IntegrableOn (fun Z => kernel p s X Z * kernel p t Z V) p.domain
        (Operators.torusLaw p.N p.M) ∧
      kernel p ⟨s.val + t.val, add_pos s.property t.property⟩ X V =
        ∫ Z in p.domain, kernel p s X Z * kernel p t Z V
          ∂Operators.torusLaw p.N p.M) :
    IntegrableOn (fun Z => kernel p s X Z * symKernel p t Z Y) p.domain
      (Operators.torusLaw p.N p.M) ∧
    symKernel p ⟨s.val + t.val, add_pos s.property t.property⟩ X Y =
      ∫ Z in p.domain, kernel p s X Z * symKernel p t Z Y
        ∂Operators.torusLaw p.N p.M := by
  classical
  have hint (τ : Equiv.Perm (Fin p.N)) :=
    (hconv (fun i => Y (τ i)) (permuted_mem hpi τ hY)).1
  have heq : (fun Z => kernel p s X Z * symKernel p t Z Y) =
      (fun Z => (p.N.factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin p.N),
        kernel p s X Z * kernel p t Z (fun i => Y (τ i))) := by
    funext Z
    rw [symKernel, mul_left_comm, Finset.mul_sum]
  constructor
  · rw [heq]
    exact (integrable_finsetSum Finset.univ (fun τ _ => hint τ)).const_mul _
  · rw [heq, integral_const_mul, integral_finsetSum Finset.univ (fun τ _ => hint τ)]
    unfold symKernel
    congr 1
    apply Finset.sum_congr rfl
    intro τ _
    exact (hconv (fun i => Y (τ i)) (permuted_mem hpi τ hY)).2

theorem N17SymmetricConvolutionStatement_holds :
    SFLean.Full.Magnetic.N17SymmetricConvolutionStatement := by
  classical
  intro hconv _hherm hperm hadd _hrev hbound hborel hcell p hp hpi s t X Y hX hY
  have hmixed (σ : Equiv.Perm (Fin p.N)) :=
    kernel_symKernel_convolution hpi s t (fun i => X (σ.symm i)) Y hY
      (fun V hV => hconv hadd hbound hborel hcell p hp s t
        (fun i => X (σ.symm i)) V (permuted_mem hpi σ.symm hX) hV)
  have heq : (fun Z => symKernel p s X Z * symKernel p t Z Y) =ᵐ[
      (Operators.torusLaw p.N p.M).restrict p.domain]
      (fun Z => (p.N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin p.N),
        kernel p s (fun i => X (σ.symm i)) Z * symKernel p t Z Y) := by
    filter_upwards [ae_restrict_mem hp.2.1.measurableSet] with Z hZ
    calc
      _ = (p.N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin p.N),
          kernel p s X (fun i => Z (σ i)) * symKernel p t Z Y := by
        rw [symKernel, mul_assoc, Finset.sum_mul]
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro σ _
        rw [kernel_permute_right hp hpi hperm s σ X Z hX hZ]
  constructor
  · exact ((integrable_finsetSum Finset.univ
      (fun σ _ => (hmixed σ).1)).const_mul _).congr heq.symm
  · rw [integral_congr_ae heq, integral_const_mul,
      integral_finsetSum Finset.univ (fun σ _ => (hmixed σ).1)]
    simp_rw [← (hmixed _).2]
    simp_rw [symKernel_permute_left hp hpi hperm _ _ X Y hX hY]
    simp [Fintype.card_perm, nsmul_eq_mul, Nat.factorial_ne_zero]

end SFLean.Full.W.MGX069
