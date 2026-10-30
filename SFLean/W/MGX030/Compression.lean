module

public import SFLean.W.MGX030.FiniteTrace
public import SFLean.Full.Operators.Fix.Reuse.OPW064.PairAlgebra

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators ComplexConjugate ENNReal

namespace SFLean.Full.W.MGX030

open SFLean.Full.Operators
open SFLean.Full.Operators.Fix.Reuse.OPW064

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι]

def combinationMap (Q : Submodule ℂ (FormJet H ι)) {n : ℕ} (u : Fin n → Q) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] Q where
  toFun x := ∑ i, x i • u i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem combinationMap_basis (Q : Submodule ℂ (FormJet H ι)) {n : ℕ}
    (u : Fin n → Q) (i : Fin n) :
    combinationMap Q u (EuclideanSpace.basisFun (Fin n) ℂ i) = u i := by
  classical
  simp [combinationMap, EuclideanSpace.basisFun_apply, PiLp.single_apply]

theorem pair_left_combination (Q : Submodule ℂ (FormJet H ι))
    {b : FormJet H ι → FormJet H ι → ℂ} {q : FormJet H ι → ℝ}
    (hb : FormPairLaws (Q : Set _) b q) {n : ℕ} (u : Fin n → Q)
    (c : Fin n → ℂ) (v : Q) :
    b (↑(∑ i, c i • u i) : FormJet H ι) v = ∑ i, conj (c i) * b (u i) v := by
  rw [hb.2.1 _ (∑ i, c i • u i).property _ v.property, pair_sum Q hb, star_sum]
  apply Finset.sum_congr rfl
  intro i _
  change star (b v (c i • (u i : FormJet H ι))) = _
  rw [pair_smul Q hb, star_mul, ← hb.2.1 _ (u i).property _ v.property]
  exact mul_comm _ _

def compressionMap (Q : Submodule ℂ (FormJet H ι))
    {b : FormJet H ι → FormJet H ι → ℂ} {q : FormJet H ι → ℝ}
    (hb : FormPairLaws (Q : Set _) b q) {n : ℕ} (u : Fin n → Q) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi (fun i => (rightPair Q hb (u i)).comp (combinationMap Q u)))

theorem compressionMap_inner (Q : Submodule ℂ (FormJet H ι))
    {b : FormJet H ι → FormJet H ι → ℂ} {q : FormJet H ι → ℝ}
    (hb : FormPairLaws (Q : Set _) b q) {n : ℕ} (u : Fin n → Q)
    (x y : EuclideanSpace ℂ (Fin n)) :
    inner ℂ x (compressionMap Q hb u y) =
      b (combinationMap Q u x) (combinationMap Q u y) := by
  calc
    _ = ∑ i, conj (x i) * b (u i) (combinationMap Q u y) := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      change b (u i) (combinationMap Q u y) * conj (x i) = _
      exact mul_comm _ _
    _ = _ := (pair_left_combination Q hb u (fun i => x i) (combinationMap Q u y)).symm

theorem compressionMap_symmetric (Q : Submodule ℂ (FormJet H ι))
    {b : FormJet H ι → FormJet H ι → ℂ} {q : FormJet H ι → ℝ}
    (hb : FormPairLaws (Q : Set _) b q) {n : ℕ} (u : Fin n → Q) :
    (compressionMap Q hb u).IsSymmetric := by
  intro x y
  rw [← inner_conj_symm, compressionMap_inner, compressionMap_inner,
    hb.2.1 _ (combinationMap Q u y).property _ (combinationMap Q u x).property]
  simp only [starRingEnd_apply, star_star]

theorem orthonormal_heat_le_partition (Q : Submodule ℂ (FormJet H ι))
    {b : FormJet H ι → FormJet H ι → ℂ} {q : FormJet H ι → ℝ}
    (hb : FormPairLaws (Q : Set _) b q) {n : ℕ} (u : Fin n → Q)
    (ho : Orthonormal ℂ (fun i => scalar (u i : FormJet H ι))) (T : ℝ) (hT : 0 < T) :
    (∑ i, ENNReal.ofReal (Real.exp (-q (u i) / T))) ≤
      heatSum scalar (Q : Set _) q T⁻¹ := by
  let j := Q.subtype.comp (combinationMap Q u)
  let A := compressionMap Q hb u
  have hs : ∀ x, ‖scalarMap (j x)‖ = ‖x‖ := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖scalar (↑(∑ i, x i • u i) : FormJet H ι)‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_combination Q u (fun i => x i) ho]
    exact (PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℂ) x).symm
  have hq : ∀ x, q (j x) = (inner ℂ x (A x)).re := by
    intro x
    rw [compressionMap_inner, hb.1 _ (combinationMap Q u x).property, Complex.ofReal_re]
    rfl
  have hA := compressionMap_symmetric Q hb u
  let B := (hA.eigenvectorBasis finrank_euclideanSpace_fin).reindex Fin.revPerm
  let a : Fin n → ℝ := fun i => hA.eigenvalues finrank_euclideanSpace_fin i.rev
  have ha : Monotone a := by
    intro i k hik
    exact hA.eigenvalues_antitone finrank_euclideanSpace_fin (Fin.rev_le_rev.mpr hik)
  have he : ∀ i, A (B i) = (a i : ℂ) • B i := by
    intro i
    dsimp only [B, a]
    rw [OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    convert hA.apply_eigenvectorBasis finrank_euclideanSpace_fin i.rev using 1 <;> congr 1
  have h := finite_compression_heat_le scalarMap Q q j (fun x => (combinationMap Q u x).property)
    hs A hq B (EuclideanSpace.basisFun (Fin n) ℂ) a ha he T hT
  convert h using 1
  · simp only [j, LinearMap.comp_apply, Submodule.subtype_apply, combinationMap_basis]
  · congr 1

theorem orthonormal_tsum_heat_le_partition (Q : Submodule ℂ (FormJet H ι))
    {b : FormJet H ι → FormJet H ι → ℂ} {q : FormJet H ι → ℝ}
    (hb : FormPairLaws (Q : Set _) b q) {I : Type*} (u : I → Q)
    (ho : Orthonormal ℂ (fun i => scalar (u i : FormJet H ι))) (T : ℝ) (hT : 0 < T) :
    (∑' i, ENNReal.ofReal (Real.exp (-q (u i) / T))) ≤
      heatSum scalar (Q : Set _) q T⁻¹ := by
  classical
  apply tsum_le_of_sum_le' zero_le
  intro F
  let e : Fin F.card ≃ F := F.equivFin.symm
  have h := orthonormal_heat_le_partition Q hb (fun i => u (e i).val)
    (ho.comp (fun i => (e i).val) (Subtype.val_injective.comp e.injective)) T hT
  rw [show (∑ i : Fin F.card, ENNReal.ofReal (Real.exp (-q (u (e i).val) / T))) =
      ∑ i ∈ F, ENNReal.ofReal (Real.exp (-q (u i) / T)) by
    rw [e.sum_comp (fun i : F => ENNReal.ofReal (Real.exp (-q (u i.val) / T))),
      Finset.sum_coe_sort F (fun i => ENNReal.ofReal (Real.exp (-q (u i) / T)))]] at h
  exact h

end SFLean.Full.W.MGX030
