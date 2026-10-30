module

public import SFLean.Full.Response.BlockOperatorNodes
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.DFinsupp

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology BigOperators

namespace SFLean.Full.W.WRX004

open SFLean.Full.Operators SFLean.Full.Response

variable {N : ℕ} {L : Length} {a : ℝ}

/-- The finite block reconstruction as a linear map into the ambient Hilbert space. -/
def blockScalarMap (B : EnergyBlocks N L a) (k : ℕ) :
    (Fin (B.size k) → ℂ) →ₗ[ℂ] TorusL2 N L :=
  ∑ i, (LinearMap.proj i).smulRight (scalar (B.vector k i))

theorem blockScalarMap_apply (B : EnergyBlocks N L a) (k : ℕ)
    (c : Fin (B.size k) → ℂ) : blockScalarMap B k c = blockScalar B k c := by
  simp [blockScalarMap, blockScalar, blockJet, scalar, WithLp.ofLp_sum]

theorem blockHamiltonian_hermitian (B : EnergyBlocks N L a) (hB : HermitianMomenta B)
    (k : ℕ) (ϑ : R3) : (blockHamiltonian B k ϑ).IsHermitian := by
  apply Matrix.IsHermitian.add
  · exact Matrix.isHermitian_one.smul (by simp [isSelfAdjoint_iff])
  · apply Matrix.IsHermitian.smul
    · exact (isSelfAdjoint_sum Finset.univ (fun b _ =>
        (hB.1 k b).smul (by simp [isSelfAdjoint_iff]))).isHermitian
    · simp [isSelfAdjoint_iff]

/-- A finite Hermitian matrix has a surjective shift by every nonreal scalar. -/
theorem hermitian_shift_surjective {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (z : ℂ) (hz : z.im ≠ 0) :
    Function.Surjective (M + z • 1).mulVec := by
  apply Matrix.mulVec_surjective_iff_isUnit.mpr
  have hn : -z ∉ spectrum ℂ M := by
    rw [hM.spectrum_eq_image_range]
    rintro ⟨r, _, hr⟩
    have he := congrArg Complex.im hr
    simp at he
    exact hz he
  have hu := spectrum.notMem_iff.mp hn
  simpa [Algebra.algebraMap_eq_smul_one, neg_sub, sub_eq_add_neg] using hu.neg

/-- The algebraic sum of the finite block ranges. -/
def finiteBlockSpan (B : EnergyBlocks N L a) : Submodule ℂ (TorusL2 N L) :=
  ⨆ k, (blockScalarMap B k).range

theorem finiteBlockSpan_le_physical (B : EnergyBlocks N L a) (hB : SpectralBlocks B) :
    finiteBlockSpan B ≤ physicalSpace (torusFormDomain N L a) := by
  refine iSup_le fun k f hf => ?_
  obtain ⟨c, rfl⟩ := hf
  simp only [blockScalarMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.le_topologicalClosure
  exact Submodule.subset_span ⟨B.vector k i, hB.2.2.1 k i, rfl⟩

theorem finiteBlockSpan_dense (B : EnergyBlocks N L a) (hB : SpectralBlocks B) :
    Dense {f : torusSpace N L a | (f : TorusL2 N L) ∈ finiteBlockSpan B} := by
  intro f
  apply closure_subtype.mpr
  have hspan : Submodule.span ℂ (Set.range (fun i : Σ k, Fin (B.size k) =>
      scalar (B.vector i.1 i.2))) ≤ finiteBlockSpan B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨k, i⟩, rfl⟩
    apply Submodule.mem_iSup_of_mem k
    refine ⟨Pi.single i 1, ?_⟩
    simp [blockScalarMap]
  have hf : (f : TorusL2 N L) ∈
      (Submodule.span ℂ (Set.range (fun i : Σ k, Fin (B.size k) =>
        scalar (B.vector i.1 i.2)))).topologicalClosure := by
    rw [hB.2.2.2.2.1]
    exact f.property
  have hc := Submodule.topologicalClosure_mono hspan hf
  apply closure_mono _ hc
  intro x hx
  exact ⟨⟨x, finiteBlockSpan_le_physical B hB hx⟩, hx, rfl⟩

theorem finiteBlockSpan_subset_shiftedRange (B : EnergyBlocks N L a)
    (hB : SpectralBlocks B) (hH : HermitianMomenta B) (ϑ : R3)
    (z : ℂ) (hz : z.im ≠ 0) :
    {f : torusSpace N L a | (f : TorusL2 N L) ∈ finiteBlockSpan B} ⊆
      {f | ∃ g h, (g, h) ∈ finiteBlockGraph B ϑ ∧ f = h + z • g} := by
  classical
  intro f hf
  obtain ⟨v, hv, hvf⟩ := (Submodule.mem_iSup_iff_exists_finsupp
    (fun k => (blockScalarMap B k).range) (f : TorusL2 N L)).mp hf
  choose d hd using hv
  have hsolve : ∀ k, ∃ c, (blockHamiltonian B k ϑ + z • 1).mulVec c = d k := by
    intro k
    exact hermitian_shift_surjective _ (blockHamiltonian_hermitian B hH k ϑ) z hz (d k)
  choose c hc using hsolve
  have hmem (k : ℕ) (t : Fin (B.size k) → ℂ) :
      blockScalar B k t ∈ physicalSpace (torusFormDomain N L a) :=
    finiteBlockSpan_le_physical B hB
      (Submodule.mem_iSup_of_mem k ⟨t, blockScalarMap_apply B k t⟩)
  let g : torusSpace N L a := ⟨∑ k ∈ v.support, blockScalar B k (c k),
    Submodule.sum_mem _ (fun k _ => hmem k (c k))⟩
  let h : torusSpace N L a :=
    ⟨∑ k ∈ v.support, blockScalar B k ((blockHamiltonian B k ϑ).mulVec (c k)),
      Submodule.sum_mem _ (fun k _ => hmem k _)⟩
  refine ⟨g, h, ⟨v.support, c, rfl, rfl⟩, ?_⟩
  apply Subtype.ext
  change (f : TorusL2 N L) =
    (∑ k ∈ v.support, blockScalar B k ((blockHamiltonian B k ϑ).mulVec (c k))) +
      z • ∑ k ∈ v.support, blockScalar B k (c k)
  rw [← hvf]
  change (∑ k ∈ v.support, v k) = _
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← hd k, ← hc k]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← blockScalarMap_apply, map_add, map_smul]

theorem finiteBlockShift_dense (B : EnergyBlocks N L a) (hB : SpectralBlocks B)
    (hH : HermitianMomenta B) (ϑ : R3) (z : ℂ) (hz : z.im ≠ 0) :
    Dense {f : torusSpace N L a |
      ∃ g h, (g, h) ∈ finiteBlockGraph B ϑ ∧ f = h + z • g} :=
  Dense.mono (finiteBlockSpan_subset_shiftedRange B hB hH ϑ z hz)
    (finiteBlockSpan_dense B hB)

theorem FiniteBlockResolventStatement_holds :
    SFLean.Full.Response.FiniteBlockResolventStatement := by
  intro N L a B hB hH ϑ
  constructor
  · exact finiteBlockShift_dense B hB hH ϑ Complex.I (by simp)
  · simpa only [neg_smul, sub_eq_add_neg] using
      finiteBlockShift_dense B hB hH ϑ (-Complex.I) (by simp)

end SFLean.Full.W.WRX004
