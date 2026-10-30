module

public import SFLean.W.DEDUP01.ContainerTests
public import SFLean.W.THX001.SpectralLower

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP01
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

theorem container_infinite (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (hj : 0 < j) (hn : nonzeroSector (.container U) r j) :
    SFLean.Full.Operators.InfiniteFormDimensionStatement
      (hilbertForm (.container U) r j : Set (HilbertJet (.container U) j)) := by
  classical
  have hne := container_allowed_nonempty U hg r j hn
  let M := SFLean.Full.Operators.Fix.Reuse.OPW012.testFunctions j (ambientRegion U) r
  have hrank : Cardinal.aleph0 ≤ Module.rank ℂ M := by
    by_contra h
    exact SFLean.Full.Operators.Fix.Reuse.OPW012.testFunctions_not_finiteDimensional
      hj (ambientRegion_open hg.1.1) hne
      (Module.rank_lt_aleph0_iff.mp (lt_of_not_ge h))
  let J : M →ₗ[ℂ] HilbertJet (.container U) j :=
    (jetEquiv (.container U) j).symm.toLinearMap.comp (containerTestJet U r j)
  have hJ : Function.Injective J := by
    intro f g he
    apply containerTestJet_scalar_injective U r j
    exact congrArg Prod.fst ((jetEquiv (.container U) j).symm.injective he)
  have hJD (f : M) : J f ∈ hilbertForm (.container U) r j := by
    change jetEquiv (.container U) j
      ((jetEquiv (.container U) j).symm (containerTestJet U r j f)) ∈
        formDomain (.container U) r j univ true
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact subset_closure (containerTestJet_mem f)
  intro k
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (R := ℂ) (M := M)
    ((Cardinal.natCast_lt_aleph0 (n := k + 1)).le.trans hrank)
  let V : Submodule ℂ M := Submodule.span ℂ (range v)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range v)
  let E : Submodule ℂ (HilbertJet (.container U) j) := V.map J
  have hinc : (E : Set (HilbertJet (.container U) j)) ⊆
      (hilbertForm (.container U) r j : Set (HilbertJet (.container U) j)) := by
    rintro _ ⟨f, _, rfl⟩
    exact hJD f
  refine ⟨E, inferInstance, ?_, hinc, ?_⟩
  · calc
      Module.finrank ℂ E = Module.finrank ℂ V :=
        (Submodule.equivMapOfInjective J hJ V).finrank_eq.symm
      _ = k + 1 := by simpa [V] using finrank_span_eq_card hv
  · intro u hu v hv he
    apply (jetEquiv (.container U) j).injective
    exact SFLean.Full.W.THX001.form_scalar_injOn (.container U) r j univ true
      (hinc hu) (hinc hv) he

end SFLean.Full.W.DEDUP01
