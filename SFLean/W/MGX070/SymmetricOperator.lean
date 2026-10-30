module

public import SFLean.Full.Magnetic.KernelNodes
public import SFLean.W.OPW009.Measure

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX070
open SFLean.Full.Magnetic
open SFLean.Full.W.OPW009

def permutationEquiv (p : Problem) (σ : Equiv.Perm (Fin p.N)) : State p ≃ᵐ State p :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin p.N => Operators.Torus p.M) σ.symm

theorem permutationEquiv_apply (p : Problem) (σ : Equiv.Perm (Fin p.N)) (X : State p) :
    permutationEquiv p σ X = fun i => X (σ i) := by
  funext i
  simp [permutationEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

theorem permutationEquiv_preserving (p : Problem) (σ : Equiv.Perm (Fin p.N)) :
    MeasurePreserving (permutationEquiv p σ)
      (Operators.torusLaw p.N p.M) (Operators.torusLaw p.N p.M) := by
  convert (torusPermute_measurePreserving (L := p.M) σ) using 1
  funext X
  exact permutationEquiv_apply p σ X

theorem permutationEquiv_restrict_preserving (p : Problem) (hpi : PermutationInvariant p)
    (σ : Equiv.Perm (Fin p.N)) :
    MeasurePreserving (permutationEquiv p σ)
      ((Operators.torusLaw p.N p.M).restrict p.domain)
      ((Operators.torusLaw p.N p.M).restrict p.domain) := by
  have hpre : permutationEquiv p σ ⁻¹' p.domain = p.domain := by
    ext X
    change permutationEquiv p σ X ∈ p.domain ↔ X ∈ p.domain
    rw [permutationEquiv_apply]
    exact (hpi.1 σ X).symm
  simpa only [hpre] using (permutationEquiv_preserving p σ).restrict_preimage_emb
    (permutationEquiv p σ).measurableEmbedding p.domain

theorem permuted_transition_kernel (p : Problem) (hpi : PermutationInvariant p)
    (β : Duration)
    (hdis : ∀ f : Hilbert p, ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      IntegrableOn (fun Y => kernel p β X Y * f Y) p.domain
        (Operators.torusLaw p.N p.M) ∧
      transition p β.val f X = ∫ Y in p.domain, kernel p β X Y * f Y
        ∂Operators.torusLaw p.N p.M)
    (σ : Equiv.Perm (Fin p.N)) (f : Hilbert p) :
    ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      IntegrableOn (fun Y => kernel p β X (fun i => Y (σ i)) * f Y) p.domain
        (Operators.torusLaw p.N p.M) ∧
      transition p β.val (torusPullback σ.symm f) X =
        ∫ Y in p.domain, kernel p β X (fun i => Y (σ i)) * f Y
          ∂Operators.torusLaw p.N p.M := by
  filter_upwards [hdis (torusPullback σ.symm f)] with X hX
  have heq : (fun Y => kernel p β X Y * torusPullback σ.symm f Y) =ᵐ[
      (Operators.torusLaw p.N p.M).restrict p.domain]
      fun Y => kernel p β X Y * f (fun i => Y (σ.symm i)) := by
    filter_upwards [ae_restrict_of_ae (torusPullback_ae σ.symm f)] with Y hY
    rw [hY]
    rfl
  have hbase := hX.1.congr heq
  have hmp := permutationEquiv_restrict_preserving p hpi σ
  have hc := (hmp.integrable_comp_emb (permutationEquiv p σ).measurableEmbedding).2 hbase
  have hi : IntegrableOn (fun Y => kernel p β X (fun i => Y (σ i)) * f Y) p.domain
      (Operators.torusLaw p.N p.M) := by
    simpa only [IntegrableOn, Function.comp_def, permutationEquiv_apply,
      Equiv.apply_symm_apply] using hc
  refine ⟨hi, hX.2.trans ((integral_congr_ae heq).trans ?_)⟩
  symm
  simpa only [permutationEquiv_apply, Equiv.apply_symm_apply] using
    hmp.integral_comp' (fun Y => kernel p β X Y * f (fun i => Y (σ.symm i)))

def averagedTransition (p : Problem) (β : Duration) : Hilbert p →L[ℂ] Hilbert p :=
  (p.N.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin p.N),
    (transition p β.val).comp (torusPullback σ.symm)

theorem averagedTransition_apply (p : Problem) (β : Duration) (f : Hilbert p) :
    averagedTransition p β f =ᵐ[Operators.torusLaw p.N p.M] fun X =>
      (p.N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin p.N),
        transition p β.val (torusPullback σ.symm f) X := by
  simp only [averagedTransition, smul_apply, sum_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [Lp.coeFn_smul (p.N.factorial : ℂ)⁻¹
      (∑ σ : Equiv.Perm (Fin p.N), transition p β.val (torusPullback σ.symm f)),
    Lp.coeFn_fun_finsetSum Finset.univ
      (fun σ : Equiv.Perm (Fin p.N) => transition p β.val (torusPullback σ.symm f))]
    with X hs hsum
  simpa only [Pi.smul_apply, smul_eq_mul, hsum] using hs

theorem averagedTransition_spec (p : Problem) (hpi : PermutationInvariant p) (β : Duration)
    (hdis : ∀ f : Hilbert p, ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      IntegrableOn (fun Y => kernel p β X Y * f Y) p.domain
        (Operators.torusLaw p.N p.M) ∧
      transition p β.val f X = ∫ Y in p.domain, kernel p β X Y * f Y
        ∂Operators.torusLaw p.N p.M) :
    symKernelSpec p β (averagedTransition p β) := by
  intro f
  have hall : ∀ᵐ X ∂Operators.torusLaw p.N p.M, ∀ σ : Equiv.Perm (Fin p.N),
      IntegrableOn (fun Y => kernel p β X (fun i => Y (σ i)) * f Y) p.domain
        (Operators.torusLaw p.N p.M) ∧
      transition p β.val (torusPullback σ.symm f) X =
        ∫ Y in p.domain, kernel p β X (fun i => Y (σ i)) * f Y
          ∂Operators.torusLaw p.N p.M :=
    ae_all_iff.2 (fun σ => permuted_transition_kernel p hpi β hdis σ f)
  have hresult : ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      IntegrableOn (fun Y => symKernel p β X Y * f Y) p.domain
        (Operators.torusLaw p.N p.M) ∧
      averagedTransition p β f X =
        ∫ Y in p.domain, symKernel p β X Y * f Y ∂Operators.torusLaw p.N p.M := by
    filter_upwards [hall, averagedTransition_apply p β f] with X hX hA
    have his : IntegrableOn
        (fun Y => ∑ σ : Equiv.Perm (Fin p.N), kernel p β X (fun i => Y (σ i)) * f Y)
        p.domain (Operators.torusLaw p.N p.M) :=
      integrable_finsetSum Finset.univ (fun σ _ => (hX σ).1)
    have hfun : (fun Y => symKernel p β X Y * f Y) =
        fun Y => (p.N.factorial : ℂ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin p.N), kernel p β X (fun i => Y (σ i)) * f Y := by
      funext Y
      simp only [symKernel, mul_assoc, Finset.sum_mul]
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact his.const_mul _
    · rw [hA, hfun, integral_const_mul, integral_finsetSum Finset.univ
        (fun σ _ => (hX σ).1)]
      congr 1
      exact Finset.sum_congr rfl (fun σ _ => (hX σ).2)
  exact ⟨hresult.mono (fun _ h => h.1), hresult.mono (fun _ h => h.2)⟩

theorem N18SymmetricOperatorStatement_holds :
    SFLean.Full.Magnetic.N18SymmetricOperatorStatement := by
  intro hdis _hperm h8 hlaw hkill hcell p hp hpi β
  apply Classical.epsilon_spec
  exact ⟨averagedTransition p β,
    averagedTransition_spec p hpi β (hdis h8 hlaw hkill hcell p hp β)⟩

end SFLean.Full.W.MGX070
