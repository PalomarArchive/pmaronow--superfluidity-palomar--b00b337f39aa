module

public import SFLean.W.THW009.StateOperator
public import SFLean.W.THW016.EntropySums
public import SFLean.Full.Entropy.Vendor.TraceSpectral

@[expose] public section

noncomputable section

open scoped BigOperators Topology ComplexOrder

namespace SFLean.Full.W.THX002

open SFLean.Full.Thermal.Energy InnerProductSpace

def stateOperator {g : Geometry} {j : ℕ} (σ : State g j) :
    Scalar g j →L[ℂ] Scalar g j :=
  ∑' k, THW009.weightedRank σ.weight (fun k => (σ.vector k).1) k

theorem stateOperator_summable {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) :
    Summable (THW009.weightedRank σ.weight (fun k => (σ.vector k).1)) :=
  THW009.weightedRank_summable _ _ hσ.1 hσ.2.1.summable hσ.2.2.1

theorem stateOperator_density {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) {I : Type*} (b : HilbertBasis I ℂ (Scalar g j)) :
    SFLean.Full.Entropy.Density b (stateOperator σ) := by
  refine ⟨?_, THW009.weightedRank_trace b _ _ hσ.1 hσ.2.1 hσ.2.2.1⟩
  exact ContinuousLinearMap.nonneg_iff_isPositive.mp
    (THW009.weightedRank_positive _ _ hσ.1)

theorem stateOperator_pair {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (u v : Scalar g j) :
    inner ℂ u (stateOperator σ v) = statePair σ u v :=
  THW009.weightedRank_pair _ _ (stateOperator_summable hσ) u v

theorem stateOperator_eigenvector {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) {k : ℕ} (hk : 0 < σ.weight k) :
    stateOperator σ (σ.vector k).1 = (σ.weight k : ℂ) • (σ.vector k).1 := by
  apply (hasSum_apply (stateOperator_summable hσ).hasSum (σ.vector k).1).unique
  convert hasSum_ite_eq k ((σ.weight k : ℂ) • (σ.vector k).1) using 1
  funext l
  by_cases hlk : l = k
  · subst l
    simp only [THW009.weightedRank, smul_apply, rankOne_apply]
    simp [inner_self_eq_norm_sq_to_K, hσ.2.2.1 k hk]
  · by_cases hl : σ.weight l = 0
    · simp [THW009.weightedRank, hl, hlk]
    · have hpos : 0 < σ.weight l := lt_of_le_of_ne (hσ.1 l) (Ne.symm hl)
      simp only [THW009.weightedRank, smul_apply, rankOne_apply]
      simp [hlk, hσ.2.2.2 l k hpos hk hlk]

theorem state_positive_orthonormal {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) :
    Orthonormal ℂ (fun k : {k // 0 < σ.weight k} => (σ.vector k).1) := by
  rw [orthonormal_iff_ite]
  intro k l
  by_cases hkl : k = l
  · subst l
    simp [inner_self_eq_norm_sq_to_K, hσ.2.2.1 k k.property]
  · have hne : k.val ≠ l.val := fun he => hkl (Subtype.ext he)
    simp [hkl, hσ.2.2.2 k l k.property l.property hne]

theorem stateOperator_entropy_hasSum {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (hf : finiteEntropy σ) {I : Type*}
    (a : HilbertBasis I ℂ (Scalar g j)) :
    HasSum (SFLean.Full.Entropy.diagonal a
      (SFLean.Full.Entropy.entropyOp (stateOperator σ))) (entropy σ) := by
  classical
  obtain ⟨w, b, hw, hb⟩ :=
    (state_positive_orthonormal hσ).toSubtypeRange.exists_hilbertBasis_extension
  let e : {k // 0 < σ.weight k} → w := fun k => ⟨(σ.vector k).1, hw ⟨k, rfl⟩⟩
  have hbe (k : {k // 0 < σ.weight k}) : b (e k) = (σ.vector k).1 :=
    congrFun hb (e k)
  have hinj : Function.Injective e := by
    intro k l hkl
    apply (state_positive_orthonormal hσ).linearIndependent.injective
    exact congrArg Subtype.val hkl
  have hzero (l : w) (hl : l ∉ Set.range e) : stateOperator σ (b l) = 0 := by
    apply (hasSum_apply (stateOperator_summable hσ).hasSum (b l)).unique
    convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : Scalar g j)) 0) using 1
    funext k
    by_cases hk : σ.weight k = 0
    · simp [THW009.weightedRank, hk]
    · have hpos : 0 < σ.weight k := lt_of_le_of_ne (hσ.1 k) (Ne.symm hk)
      have hne : e ⟨k, hpos⟩ ≠ l := fun hh => hl ⟨⟨k, hpos⟩, hh⟩
      have ho := b.orthonormal.inner_eq_zero hne
      rw [hbe] at ho
      simp only [THW009.weightedRank, smul_apply, rankOne_apply, ho, zero_smul,
        smul_zero]
  have hA := stateOperator_density hσ a
  have hdiag (k : {k // 0 < σ.weight k}) :
      SFLean.Full.Entropy.diagonal b
        (SFLean.Full.Entropy.entropyOp (stateOperator σ)) (e k) =
          Real.negMulLog (σ.weight k) := by
    change (inner ℂ (b (e k))
      (SFLean.Full.Entropy.Vendor.QuantumTrace.entropyOperator (stateOperator σ)
        (b (e k)))).re = _
    rw [hbe, SFLean.Full.Entropy.Vendor.QuantumTrace.entropyOperator_apply_eigenvector
      hA.1.isSymmetric (stateOperator_eigenvector hσ k.property),
      inner_smul_right, inner_self_eq_norm_sq_to_K, hσ.2.2.1 k k.property]
    simp
  have hdiagzero (l : w) (hl : l ∉ Set.range e) :
      SFLean.Full.Entropy.diagonal b
        (SFLean.Full.Entropy.entropyOp (stateOperator σ)) l = 0 := by
    have he : stateOperator σ (b l) = ((0 : ℝ) : ℂ) • b l := by
      simpa using hzero l hl
    change (inner ℂ (b l)
      (SFLean.Full.Entropy.Vendor.QuantumTrace.entropyOperator (stateOperator σ)
        (b l))).re = 0
    rw [SFLean.Full.Entropy.Vendor.QuantumTrace.entropyOperator_apply_eigenvector
      hA.1.isSymmetric he]
    simp
  have hsupp : Function.support (fun k => Real.negMulLog (σ.weight k)) ⊆
      {k | 0 < σ.weight k} := by
    intro k hk
    by_contra hn
    have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hn) (hσ.1 k)
    exact hk (by simp [hz])
  have hs : HasSum (fun k : {k // 0 < σ.weight k} => Real.negMulLog (σ.weight k))
      (entropy σ) :=
    (hasSum_subtype_iff_of_support_subset hsupp).mpr (THW016.hasSum_entropy hσ hf)
  have ht : HasSum (SFLean.Full.Entropy.diagonal b
      (SFLean.Full.Entropy.entropyOp (stateOperator σ))) (entropy σ) := by
    apply (hinj.hasSum_iff hdiagzero).mp
    simpa only [Function.comp_def, hdiag] using hs
  exact SFLean.Full.Entropy.Vendor.QuantumTrace.hasSum_trace_basis b a
    (SFLean.Full.Entropy.Vendor.QuantumTrace.entropyOperator_positive hA.1
      (SFLean.Full.Entropy.Vendor.QuantumTrace.norm_le_trace a hA.1 hA.2)) ht

theorem stateOperator_finiteEntropy {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (hf : finiteEntropy σ) {I : Type*}
    (a : HilbertBasis I ℂ (Scalar g j)) :
    SFLean.Full.Entropy.FiniteEntropy a (stateOperator σ) :=
  (stateOperator_entropy_hasSum hσ hf a).summable

theorem stateOperator_entropy {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (hf : finiteEntropy σ) {I : Type*}
    (a : HilbertBasis I ℂ (Scalar g j)) :
    SFLean.Full.Entropy.entropy a (stateOperator σ) = entropy σ :=
  (stateOperator_entropy_hasSum hσ hf a).tsum_eq

theorem stateOperator_eq_of_statePair_eq {g : Geometry} {j : ℕ} {σ ρ : State g j}
    (hσ : spectralStateValid σ) (hρ : spectralStateValid ρ)
    (he : ∀ u v, statePair σ u v = statePair ρ u v) :
    stateOperator σ = stateOperator ρ := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [stateOperator_pair hσ, stateOperator_pair hρ, he]

theorem entropy_eq_of_statePair_eq {g : Geometry} {j : ℕ} {σ ρ : State g j}
    (hσ : spectralStateValid σ) (hρ : spectralStateValid ρ)
    (hfσ : finiteEntropy σ) (hfρ : finiteEntropy ρ)
    (he : ∀ u v, statePair σ u v = statePair ρ u v) : entropy σ = entropy ρ := by
  let a := OAI.HardSphere.Density.basis (Scalar g j)
  rw [← stateOperator_entropy hσ hfσ a, ← stateOperator_entropy hρ hfρ a,
    stateOperator_eq_of_statePair_eq hσ hρ he]

end SFLean.Full.W.THX002
