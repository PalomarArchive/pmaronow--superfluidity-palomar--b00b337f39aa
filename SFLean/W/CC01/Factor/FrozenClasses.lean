module

public import SFLean.W.CC01.Dens.FrozenClasses
public import SFLean.Full.NCRI.LocalNodes

@[expose] public section

noncomputable section
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.CC01.Factor
open SFLean.Full.NCRI.Local
open SFLean.Full.W.CC01.Dens (finiteClass finite_class_average)

/-- The full permutations that share the same exposed assignment on frozen rows. -/
def agreesOutside (p : Parameters) (L : Allocation p)
    (σ τ : Equiv.Perm (Row p)) : Prop :=
  ∀ i ∉ retained p L, σ i = τ i

theorem agreesOutside_equivalence (p : Parameters) (L : Allocation p) :
    Equivalence (agreesOutside p L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ i _
    rfl
  · intro σ τ h i hi
    exact (h i hi).symm
  · intro σ τ υ hστ hτυ i hi
    exact (hστ i hi).trans (hτυ i hi)

theorem frozen_permutation_average (p : Parameters) (L : Allocation p)
    (f : Equiv.Perm (Row p) → ℝ≥0∞) :
    (∑ σ, ((finiteClass (agreesOutside p L) σ).card : ℝ≥0∞)⁻¹ *
      ∑ τ ∈ finiteClass (agreesOutside p L) σ, f τ) = ∑ τ, f τ :=
  finite_class_average (agreesOutside p L) (agreesOutside_equivalence p L) f

end SFLean.Full.W.CC01.Factor
