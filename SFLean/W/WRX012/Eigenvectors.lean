module

public import SFLean.Full.Response.MomentumNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW064.PairAlgebra

@[expose] public section

noncomputable section
set_option autoImplicit false

open Set
open scoped BigOperators
open SFLean.Full.Operators

namespace SFLean.Full.W.WRX012

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

theorem scalar_mem_physical (D : Set (FormJet H ι))
    {w : FormJet H ι} (hw : w ∈ D) : scalar w ∈ physicalSpace D :=
  subset_closure (Submodule.subset_span ⟨w, hw, rfl⟩)

/-- Completeness determines a vector from its coefficients in the eigenfamily. -/
theorem complete_family_ext (D : Set (FormJet H ι)) (u : ℕ → FormJet H ι)
    (hc : (Submodule.span ℂ (Set.range (fun n => scalar (u n)))).topologicalClosure =
      physicalSpace D) (x : H) (hx : x ∈ physicalSpace D)
    (hi : ∀ n, inner ℂ (scalar (u n)) x = 0) : x = 0 := by
  have hs : Submodule.span ℂ (Set.range (fun n => scalar (u n))) ≤ (ℂ ∙ x)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hi n)
  have hcl := (Submodule.span ℂ (Set.range (fun n => scalar (u n)))).topologicalClosure_minimal
    hs (Submodule.isClosed_orthogonal _)
  rw [hc] at hcl
  exact inner_self_eq_zero.mp
    (Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self x) (hcl hx))

/-- Weak eigenvectors at different energies have zero mutual coefficient. -/
theorem eigen_coefficient_zero (D : Set (FormJet H ι)) (e : ℕ → ℝ)
    (u : ℕ → FormJet H ι) (hu : IsEigenfamily D kineticPair e u)
    (w : FormJet H ι) (hw : w ∈ D) (x : ℝ)
    (hweak : ∀ v ∈ D, kineticPair v w = (x : ℂ) * inner ℂ (scalar v) (scalar w))
    (n : ℕ) (hne : e n ≠ x) : inner ℂ (scalar (u n)) (scalar w) = 0 := by
  have hb := kineticPairLaws D
  have hh : kineticPair (u n) w = (e n : ℂ) * inner ℂ (scalar (u n)) (scalar w) := by
    rw [hb.2.1 _ (hu.1 n) _ hw, hu.2.2.2.2 n w hw,
      Complex.star_def, map_mul, Complex.conj_ofReal, inner_conj_symm]
  have hz : ((e n : ℂ) - (x : ℂ)) * inner ℂ (scalar (u n)) (scalar w) = 0 := by
    rw [sub_mul, ← hh, ← hweak (u n) (hu.1 n), sub_self]
  exact (mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (fun h => hne (Complex.ofReal_injective h)))

/-- Each weak eigenvector is its finite expansion in the matching energy fiber. -/
theorem finite_energy_expansion {α : Type*} [Fintype α]
    (D : Set (FormJet H ι)) (e : ℕ → ℝ) (u : ℕ → FormJet H ι)
    (hu : IsEigenfamily D kineticPair e u) (x : ℝ) (q : α → ℕ)
    (hq : Function.Injective q) (hqe : ∀ j, e (q j) = x)
    (hcover : ∀ n, e n = x → ∃ j, q j = n)
    (w : FormJet H ι) (hw : w ∈ D)
    (hweak : ∀ v ∈ D, kineticPair v w = (x : ℂ) * inner ℂ (scalar v) (scalar w)) :
    scalar w = ∑ j, inner ℂ (scalar (u (q j))) (scalar w) • scalar (u (q j)) := by
  classical
  let c (j : α) := inner ℂ (scalar (u (q j))) (scalar w)
  let s := ∑ j, c j • scalar (u (q j))
  have hs : s ∈ physicalSpace D := by
    exact (physicalSpace D).sum_mem fun j _ =>
      (physicalSpace D).smul_mem _ (scalar_mem_physical D (hu.1 (q j)))
  apply sub_eq_zero.mp
  apply complete_family_ext D u hu.2.2.1 (scalar w - s)
    ((physicalSpace D).sub_mem (scalar_mem_physical D hw) hs)
  intro n
  rw [inner_sub_right]
  apply sub_eq_zero.mpr
  by_cases hn : e n = x
  · obtain ⟨j, rfl⟩ := hcover n hn
    exact ((hu.2.1.comp q hq).inner_right_fintype c j).symm
  · rw [eigen_coefficient_zero D e u hu w hw x hweak n hn]
    change 0 = inner ℂ (scalar (u n)) (∑ j, c j • scalar (u (q j)))
    rw [inner_sum]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [inner_smul_right, hu.2.1.2 ?_, mul_zero]
    intro hh
    exact hn (hh ▸ hqe j)

/-- A nonzero weak eigenvector has an energy in the complete eigenfamily. -/
theorem weak_energy_covered (D : Set (FormJet H ι)) (e : ℕ → ℝ)
    (u : ℕ → FormJet H ι) (hu : IsEigenfamily D kineticPair e u)
    (w : FormJet H ι) (hw : w ∈ D) (x : ℝ)
    (hweak : ∀ v ∈ D, kineticPair v w = (x : ℂ) * inner ℂ (scalar v) (scalar w))
    (hne : scalar w ≠ 0) : ∃ n, e n = x := by
  by_contra h
  push_neg at h
  exact hne (complete_family_ext D u hu.2.2.1 (scalar w) (scalar_mem_physical D hw)
    (fun n => eigen_coefficient_zero D e u hu w hw x hweak n (h n)))

/-- A finite combination of vectors of one energy remains a weak eigenvector. -/
theorem constant_energy_combination {α : Type*} [Fintype α]
    (Q : Submodule ℂ (FormJet H ι)) (v : α → Q) (x : ℝ)
    (he : ∀ j (w : Q), kineticPair (w : FormJet H ι) (v j : FormJet H ι) =
      (x : ℂ) * inner ℂ (scalar (w : FormJet H ι)) (scalar (v j : FormJet H ι)))
    (c : α → ℂ) (w : Q) :
    kineticPair w (↑(∑ j, c j • v j) : FormJet H ι) =
      (x : ℂ) * inner ℂ (scalar (w : FormJet H ι))
        (scalar (↑(∑ j, c j • v j) : FormJet H ι)) := by
  have hb : FormPairLaws (Q : Set (FormJet H ι)) kineticPair kinetic := kineticPairLaws _
  rw [SFLean.Full.Operators.Fix.Reuse.OPW064.pair_combination Q hb v (fun _ => x) he]
  simp only [SFLean.Full.Operators.Fix.Reuse.OPW064.scalar_combination,
    inner_sum, inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end SFLean.Full.W.WRX012
