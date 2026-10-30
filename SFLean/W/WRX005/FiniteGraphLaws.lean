module

public import SFLean.W.WRX005.FiniteGraphLinear
public import Mathlib.Algebra.Star.BigOperators

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators
namespace SFLean.Full.W.WRX005
open SFLean.Full.Response SFLean.Full.Operators

variable {N : ℕ} {L : Length} {a : ℝ}

theorem block_inner_same (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k c d) :
    inner ℂ (blockScalar B k c) (blockScalar B k d) = ∑ i, star (c i) * d i := by
  have ho : Orthonormal ℂ (fun i => scalar (B.vector k i)) :=
    hB.2.2.2.1.comp (fun i => ⟨k, i⟩) (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  simpa only [blockScalar_sum, RCLike.star_def] using ho.inner_sum c d Finset.univ

theorem block_inner_ne (B : EnergyBlocks N L a) (hB : SpectralBlocks B)
    (k l : ℕ) (hkl : k ≠ l) (c d) :
    inner ℂ (blockScalar B k c) (blockScalar B l d) = 0 := by
  classical
  have ho := orthonormal_iff_ite.mp hB.2.2.2.1
  have hzero (i : Fin (B.size k)) (j : Fin (B.size l)) :
      inner ℂ (scalar (B.vector k i)) (scalar (B.vector l j)) = 0 := by
    have hn : (⟨k,i⟩ : Σ k, Fin (B.size k)) ≠ ⟨l,j⟩ :=
      fun h => hkl (congrArg Sigma.fst h)
    simpa [hn] using ho ⟨k,i⟩ ⟨l,j⟩
  simp [blockScalar_sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hzero]

theorem blockHamiltonian_hermitian (B : EnergyBlocks N L a) (hH : HermitianMomenta B)
    (k : ℕ) (ϑ : R3) : (blockHamiltonian B k ϑ).IsHermitian := by
  unfold blockHamiltonian
  apply Matrix.IsHermitian.add
  · exact Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])
  · apply Matrix.IsHermitian.smul ?_ (by simp [IsSelfAdjoint])
    unfold blockMomentum
    apply isSelfAdjoint_sum
    intro b _
    exact (hH.1 k b).smul (by simp [IsSelfAdjoint])

theorem hermitian_coefficient_symmetry {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) (c e : Fin d → ℂ) :
    (∑ i, star ((A.mulVec c) i) * e i) = ∑ i, star (c i) * (A.mulVec e) i := by
  have h := hA.star_dotProduct_mulVec_comm e c
  simpa only [dotProduct, star_sum, star_mul, star_star, Pi.star_apply, mul_comm] using h

theorem block_action_symmetric (B : EnergyBlocks N L a) (hB : SpectralBlocks B)
    (hH : HermitianMomenta B) (ϑ : R3) (k l : ℕ) (c d) :
    inner ℂ (blockScalar B k ((blockHamiltonian B k ϑ).mulVec c)) (blockScalar B l d) =
      inner ℂ (blockScalar B k c) (blockScalar B l ((blockHamiltonian B l ϑ).mulVec d)) := by
  by_cases hkl : k = l
  · subst l
    rw [block_inner_same B hB, block_inner_same B hB]
    exact hermitian_coefficient_symmetry _ (blockHamiltonian_hermitian B hH k ϑ) c d
  · rw [block_inner_ne B hB k l hkl, block_inner_ne B hB k l hkl]

theorem finiteBlockGraph_symmetric (B : EnergyBlocks N L a) (hB : SpectralBlocks B)
    (hH : HermitianMomenta B) (ϑ : R3) :
    SymmetricRelation (torusSpace N L a) (finiteBlockGraph B ϑ) := by
  intro f g hfg h k hhk
  obtain ⟨s, c, hf, hg⟩ := hfg
  obtain ⟨t, d, hh, hk⟩ := hhk
  change inner ℂ (g : TorusL2 N L) (h : TorusL2 N L) =
    inner ℂ (f : TorusL2 N L) (k : TorusL2 N L)
  rw [hf, hg, hh, hk]
  simp only [sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact block_action_symmetric B hB hH ϑ j i (c j) (d i)

theorem FiniteBlockGraphLawsStatement_holds : FiniteBlockGraphLawsStatement := by
  intro N L a B hB hH ϑ
  exact ⟨⟨finiteBlockSubmodule B hB ϑ, rfl⟩,
    finiteBlockGraph_symmetric B hB hH ϑ, finiteBlockGraph_dense B hB ϑ⟩

end SFLean.Full.W.WRX005
