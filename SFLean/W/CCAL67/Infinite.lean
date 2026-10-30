module

public import SFLean.W.CCAL67.Forms
public import SFLean.W.DEDUP01.ContainerTests

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL67
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL67
open SFLean.Full.W.THW007

theorem labelled_allowed_nonempty (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ)
    (hn : ∃ u ∈ formDomain (.container U) r j univ false, ‖u.1‖ = 1) :
    (Operators.containerAllowed j (DEDUP01.ambientRegion U) r).Nonempty := by
  obtain ⟨u, hu, hnorm⟩ := hn
  have hs := (THW018.scalarCarrier_subset_physicalScalar
    (.container U) hg r j false (subset_closure ⟨u, hu, rfl⟩)).1
  by_contra h
  have hz : u.1 = 0 := by
    apply Lp.ext
    filter_upwards [hs, Lp.coeFn_zero ℂ 2 (configLaw (.container U) j)] with X hX h0
    rw [h0]
    apply hX
    intro hallowed
    exact h ⟨DEDUP01.configAmbient j X,
      (DEDUP01.configAmbient_allowed U r j X).mpr hallowed⟩
  simp [hz] at hnorm

theorem labelled_infinite (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (hj : 0 < j)
    (hn : ∃ u ∈ formDomain (.container U) r j univ false, ‖u.1‖ = 1) :
    Operators.InfiniteFormDimensionStatement
      (labelledForm (.container U) r j : Set (HilbertJet (.container U) j)) := by
  have hne := labelled_allowed_nonempty U hg r j hn
  let M := Operators.Fix.Reuse.OPW012.testFunctions j (DEDUP01.ambientRegion U) r
  have hrank : Cardinal.aleph0 ≤ Module.rank ℂ M := by
    by_contra h
    exact Operators.Fix.Reuse.OPW012.testFunctions_not_finiteDimensional
      hj (DEDUP01.ambientRegion_open hg.1.1) hne
      (Module.rank_lt_aleph0_iff.mp (lt_of_not_ge h))
  let J : M →ₗ[ℂ] HilbertJet (.container U) j :=
    (jetEquiv (.container U) j).symm.toLinearMap.comp (DEDUP01.containerTestJet U r j)
  have hJ : Function.Injective J := by
    intro f g he
    apply DEDUP01.containerTestJet_scalar_injective U r j
    exact congrArg Prod.fst ((jetEquiv (.container U) j).symm.injective he)
  have hJD (f : M) : J f ∈ labelledForm (.container U) r j := by
    change jetEquiv (.container U) j
      ((jetEquiv (.container U) j).symm (DEDUP01.containerTestJet U r j f)) ∈
        formDomain (.container U) r j univ false
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact bosonicDomain_subset_labelled _ _ _ _ (subset_closure
      (DEDUP01.containerTestJet_mem f))
  intro k
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (R := ℂ) (M := M)
    ((Cardinal.natCast_lt_aleph0 (n := k + 1)).le.trans hrank)
  let V : Submodule ℂ M := Submodule.span ℂ (range v)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range v)
  let E : Submodule ℂ (HilbertJet (.container U) j) := V.map J
  have hinc : (E : Set (HilbertJet (.container U) j)) ⊆
      (labelledForm (.container U) r j : Set (HilbertJet (.container U) j)) := by
    rintro _ ⟨f, _, rfl⟩
    exact hJD f
  refine ⟨E, inferInstance, ?_, hinc, ?_⟩
  · calc
      Module.finrank ℂ E = Module.finrank ℂ V :=
        (Submodule.equivMapOfInjective J hJ V).finrank_eq.symm
      _ = k + 1 := by simpa [V] using finrank_span_eq_card hv
  · intro u hu v hv he
    apply (jetEquiv (.container U) j).injective
    exact THX001.form_scalar_injOn (.container U) r j univ false
      (hinc hu) (hinc hv) he

end SFLean.Full.W.CCAL67
