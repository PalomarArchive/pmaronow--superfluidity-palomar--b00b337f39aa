module

public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

noncomputable section
open scoped BigOperators

namespace SFLean.Full.W.SDX035

variable {S : Type*} [Fintype S] {E : S → Type*} {J : S → Type*}
  [∀ s, NormedAddCommGroup (E s)] [∀ s, InnerProductSpace ℂ (E s)]

theorem inner_single_left [DecidableEq S] (s : S) (u : E s) (f : PiLp 2 E) :
    inner ℂ (PiLp.single 2 s u) f = inner ℂ u (f s) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    simp [Pi.single_eq_of_ne hts]
  · simp

def sectorVectors (b : ∀ s, HilbertBasis (J s) ℂ (E s)) :
    (Σ s, J s) → PiLp 2 E := by
  classical
  exact fun j => PiLp.single 2 j.1 (b j.1 j.2)

theorem sectorVectors_orthonormal (b : ∀ s, HilbertBasis (J s) ℂ (E s)) :
    Orthonormal ℂ (sectorVectors b) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨s, i⟩ ⟨t, j⟩
  by_cases hst : s = t
  · subst t
    simpa [sectorVectors, inner_single_left] using
      (orthonormal_iff_ite.mp (b s).orthonormal i j)
  · simp [sectorVectors, inner_single_left, hst]

theorem sectorVectors_orthogonal (b : ∀ s, HilbertBasis (J s) ℂ (E s)) :
    (Submodule.span ℂ (Set.range (sectorVectors b)))ᗮ = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  apply PiLp.ext
  intro s
  apply (b s).repr.injective
  ext j
  have h := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self (⟨s, j⟩ : Σ s, J s))) hf
  simpa [HilbertBasis.repr_apply_apply, sectorVectors, inner_single_left] using h

variable [∀ s, CompleteSpace (E s)]

def finiteSumBasis (b : ∀ s, HilbertBasis (J s) ℂ (E s)) :
    HilbertBasis (Σ s, J s) ℂ (PiLp 2 E) :=
  HilbertBasis.mkOfOrthogonalEqBot (sectorVectors_orthonormal b)
    (sectorVectors_orthogonal b)

theorem finiteSumBasis_inner (b : ∀ s, HilbertBasis (J s) ℂ (E s))
    (j : Σ s, J s) (f : PiLp 2 E) :
    inner ℂ (finiteSumBasis b j) f = inner ℂ (b j.1 j.2) (f j.1) := by
  classical
  simpa only [finiteSumBasis, HilbertBasis.coe_mkOfOrthogonalEqBot, sectorVectors]
    using inner_single_left j.1 (b j.1 j.2) f

end SFLean.Full.W.SDX035
