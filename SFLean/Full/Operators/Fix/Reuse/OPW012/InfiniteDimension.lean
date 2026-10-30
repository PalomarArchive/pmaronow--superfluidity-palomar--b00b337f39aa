module

public import SFLean.Full.Operators.Fix.Reuse.OPW012.Bumps

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Operators.Fix.Reuse.OPW012
open SFLean.Full.Operators

theorem ContainerInfiniteDimensionStatement_holds :
    SFLean.Full.Operators.ContainerInfiniteDimensionStatement := by
  classical
  intro N hN U a hU _ hne k
  have hrank : Cardinal.aleph0 ≤ Module.rank ℂ (testFunctions N U a) := by
    by_contra h
    exact testFunctions_not_finiteDimensional hN hU hne
      (Module.rank_lt_aleph0_iff.mp (lt_of_not_ge h))
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank
    (R := ℂ) (M := testFunctions N U a)
    ((Cardinal.natCast_lt_aleph0 (n := k + 1)).le.trans hrank)
  let V : Submodule ℂ (testFunctions N U a) := Submodule.span ℂ (range v)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range v)
  let E : Submodule ℂ (ContainerJet N) := V.map (testJet N U a)
  refine ⟨E, inferInstance, ?_, ?_, ?_⟩
  · calc
      Module.finrank ℂ E = Module.finrank ℂ V :=
        (Submodule.equivMapOfInjective (testJet N U a) (testJet_injective N U a) V).finrank_eq.symm
      _ = k + 1 := by simpa [V] using finrank_span_eq_card hv
  · rintro u ⟨f, _, rfl⟩
    exact subset_closure (testJet_mem f)
  · rintro u ⟨f, _, rfl⟩ w ⟨g, _, rfl⟩ h
    exact congrArg (testJet N U a) (testScalar_injective N U a h)

end SFLean.Full.Operators.Fix.Reuse.OPW012
