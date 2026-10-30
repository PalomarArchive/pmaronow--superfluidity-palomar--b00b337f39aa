module

public import SFLean.W.RESID217.FormExpansion
public import SFLean.W.THX002.StateEntropy

@[expose] public section

noncomputable section
open Set
open scoped BigOperators Topology

namespace SFLean.Full.W.RESID217
open SFLean.Full.Thermal.Energy

theorem stateOperator_zero {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (x : Scalar g j)
    (hx : ∀ k, 0 < σ.weight k → inner ℂ (σ.vector k).1 x = 0) :
    THX002.stateOperator σ x = 0 := by
  apply (hasSum_apply (THX002.stateOperator_summable hσ).hasSum x).unique
  convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : Scalar g j)) 0) using 1
  funext k
  by_cases hk : σ.weight k = 0
  · simp [THW009.weightedRank, hk]
  · simp only [THW009.weightedRank, smul_apply, InnerProductSpace.rankOne_apply,
      hx k (lt_of_le_of_ne (hσ.1 k) (Ne.symm hk)), zero_smul, smul_zero]

theorem stateOperator_complement_zero {g : Geometry} {r : ℝ} {j : ℕ}
    {σ : State g j} (hσ : stateValid r univ σ)
    {v : ℕ → Jet g j}
    (hc : closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j)) =
      scalarCarrier g r j true)
    {J : Type*} (c : HilbertBasis J ℂ (Scalar g j))
    (ι : ℕ → J) (hcv : ∀ k, c (ι k) = (v k).1)
    (l : J) (hl : l ∉ range ι) : THX002.stateOperator σ (c l) = 0 := by
  apply stateOperator_zero (THW062.spectralStateValid_of_stateValid hσ)
  intro k hk
  have hz : (Submodule.span ℂ (range (fun m => (v m).1))).topologicalClosure ≤
      (innerSL ℂ (c l)).ker := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨m, rfl⟩
      change inner ℂ (c l) (v m).1 = 0
      rw [← hcv]
      exact c.orthonormal.inner_eq_zero (fun he => hl ⟨m, he.symm⟩)
    · exact (innerSL ℂ (c l)).isClosed_ker
  have hm : (σ.vector k).1 ∈
      (Submodule.span ℂ (range (fun m => (v m).1))).topologicalClosure := by
    change (σ.vector k).1 ∈ closure
      (Submodule.span ℂ (range (fun m => (v m).1)) : Set (Scalar g j))
    rw [hc]
    exact subset_closure ⟨σ.vector k, (hσ.2.2.1 k hk).1, rfl⟩
  exact inner_eq_zero_symm.mp (hz hm)

theorem stateOperator_diagonal {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (v : ℕ → Jet g j) (k : ℕ) :
    (inner ℂ (v k).1 (THX002.stateOperator σ (v k).1)).re =
      THX005.spectralDiagonal σ v k := by
  have h := THW009.weightedRank_diagonal_hasSum σ.weight
    (fun i => (σ.vector i).1) (THX002.stateOperator_summable hσ) (v k).1
  have hsupp : Function.support (fun i => σ.weight i *
      ‖inner ℂ (v k).1 (σ.vector i).1‖ ^ 2) ⊆ {i | 0 < σ.weight i} := by
    intro i hi
    exact lt_of_le_of_ne (hσ.1 i) (Ne.symm (fun hz => hi (by simp [hz])))
  have hh := (hasSum_subtype_iff_of_support_subset hsupp).mpr h
  have heq := hh.tsum_eq.symm
  change (inner ℂ (v k).1 (THX002.stateOperator σ (v k).1)).re = _ at heq
  rw [heq]
  unfold THX005.spectralDiagonal
  apply tsum_congr
  intro i
  exact mul_comm _ _

theorem exists_extended_basis {g : Geometry} {j : ℕ} {v : ℕ → Jet g j}
    (hv : Orthonormal ℂ (fun k => (v k).1)) :
    ∃ (w : Set (Scalar g j)) (c : HilbertBasis w ℂ (Scalar g j))
      (ι : ℕ → w), Function.Injective ι ∧ ∀ k, c (ι k) = (v k).1 := by
  obtain ⟨w, c, hw, hcv⟩ := hv.toSubtypeRange.exists_hilbertBasis_extension
  let ι : ℕ → w := fun k => ⟨(v k).1, hw ⟨k, rfl⟩⟩
  refine ⟨w, c, ι, ?_, ?_⟩
  · intro k l hkl
    exact hv.linearIndependent.injective (congrArg Subtype.val hkl)
  · intro k
    exact congrFun hcv (ι k)

theorem stateOperator_extension_spectral {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (hpos : ∀ k, 0 < σ.weight k)
    {J : Type*} (c : HilbertBasis J ℂ (Scalar g j))
    (ι : ℕ → J) (hinj : Function.Injective ι)
    (hcv : ∀ k, c (ι k) = (σ.vector k).1) :
    SFLean.Full.Entropy.Spectral c (THX002.stateOperator σ)
      (Function.extend ι σ.weight 0) := by
  classical
  constructor
  · intro l
    by_cases hl : l ∈ range ι
    · obtain ⟨k, rfl⟩ := hl
      rw [hinj.extend_apply]
      exact hσ.1 k
    · rw [Function.extend_apply' _ _ _ hl]
      exact le_rfl
  · intro l
    by_cases hl : l ∈ range ι
    · obtain ⟨k, rfl⟩ := hl
      rw [hinj.extend_apply, hcv]
      exact THX002.stateOperator_eigenvector hσ (hpos k)
    · have hz : THX002.stateOperator σ (c l) = 0 := by
        apply stateOperator_zero hσ
        intro k _
        rw [← hcv]
        exact c.orthonormal.inner_eq_zero (fun he => hl ⟨k, he⟩)
      rw [hz, Function.extend_apply' _ _ _ hl]
      simp

end SFLean.Full.W.RESID217
