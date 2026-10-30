module

public import SFLean.W.RESID220.Forms
public import SFLean.W.DEDUP01.Basis

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID220
open SFLean.Full.Thermal.Energy SFLean.Full.W.THW007

theorem labelled_allowed_nonempty (g : Geometry) (hg : geometryValid g)
    (r : ℝ) (j : ℕ)
    (hn : ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1) :
    (allowed g r j univ).Nonempty := by
  obtain ⟨u, hu, hnorm⟩ := hn
  have hs := (SFLean.Full.W.THW018.scalarCarrier_subset_physicalScalar
    g hg r j false (subset_closure ⟨u, hu, rfl⟩)).1
  by_contra h
  have hz : u.1 = 0 := by
    apply Lp.ext
    filter_upwards [hs, Lp.coeFn_zero ℂ 2 (configLaw g j)] with X hX h0
    rw [h0]
    exact hX (fun hm => h ⟨X, hm⟩)
  simp [hz] at hnorm

theorem container_infinite_of_allowed (U : Set Point)
    (hg : geometryValid (.container U)) (r : ℝ) (j : ℕ) (hj : 0 < j)
    (hn : (allowed (.container U) r j univ).Nonempty) :
    SFLean.Full.Operators.InfiniteFormDimensionStatement
      (hilbertForm (.container U) r j : Set (HilbertJet (.container U) j)) := by
  classical
  open SFLean.Full.W.DEDUP01 in
    have hne : (SFLean.Full.Operators.containerAllowed j (ambientRegion U) r).Nonempty := by
      obtain ⟨X, hX⟩ := hn
      exact ⟨configAmbient j X, (configAmbient_allowed U r j X).mpr hX⟩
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

theorem torus_infinite_of_allowed (L : OAI.HardSphere.Length) (r : ℝ)
    (j : ℕ) (hj : 0 < j) (hn : (allowed (.torus L) r j univ).Nonempty) :
    SFLean.Full.Operators.InfiniteFormDimensionStatement
      (hilbertForm (.torus L) r j : Set (HilbertJet (.torus L) j)) := by
  have hne : (SFLean.Full.Operators.torusAllowed j L r).Nonempty := by
    obtain ⟨X, hX⟩ := hn
    exact ⟨OAI.HardSphere.project j L X, hX.2⟩
  have hinf : SFLean.Full.Operators.InfiniteFormDimensionStatement
      (SFLean.Full.Operators.torusFormDomain j L r) := by
    intro k
    obtain ⟨x, hx, hsep⟩ :=
      SFLean.Full.Operators.Fix.Reuse.OPW011.exists_separate_configurations j hj L r hne (k + 1)
    obtain ⟨f, hf⟩ := SFLean.Full.Operators.Fix.Reuse.OPW011.exists_interpolating_tests x hx hsep
    exact SFLean.Full.Operators.Fix.Reuse.OPW011.finite_jet_subspace f
      (SFLean.Full.Operators.Fix.Reuse.OPW011.interpolating_linearIndependent x f hf)
  intro k
  obtain ⟨E, hE, hdim, hsub, _⟩ := hinf k
  let := hE
  let J := (SFLean.Full.W.ARM03.operatorJet j L).toLinearEquiv
  have hinc : (E.map J.toLinearMap : Set (HilbertJet (.torus L) j)) ⊆
      (hilbertForm (.torus L) r j : Set (HilbertJet (.torus L) j)) := by
    rintro _ ⟨u, hu, rfl⟩
    exact SFLean.Full.W.ARM03.operator_domain j L r (hsub hu)
  refine ⟨E.map J.toLinearMap, ?_, ?_, hinc, ?_⟩
  · exact (J.submoduleMap E).finiteDimensional
  · rw [J.finrank_map_eq, hdim]
  · intro u hu v hv he
    apply (jetEquiv (.torus L) j).injective
    exact SFLean.Full.W.THX001.form_scalar_injOn (.torus L) r j univ true
      (hinc hu) (hinc hv) he

theorem labelled_infinite (g : Geometry) (hg : geometryValid g)
    (r : ℝ) (j : ℕ) (hj : 0 < j)
    (hn : ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1) :
    SFLean.Full.Operators.InfiniteFormDimensionStatement
      (labelledHilbertForm g r j : Set (HilbertJet g j)) := by
  have hne := labelled_allowed_nonempty g hg r j hn
  have hinf : SFLean.Full.Operators.InfiniteFormDimensionStatement
      (hilbertForm g r j : Set (HilbertJet g j)) := by
    cases g with
    | torus L => exact torus_infinite_of_allowed L r j hj hne
    | container U => exact container_infinite_of_allowed U hg r j hj hne
  intro k
  obtain ⟨E, hE, hdim, hsub, hinj⟩ := hinf k
  exact ⟨E, hE, hdim,
    fun _ hu => bosonicDomain_subset_labelled g r j univ (hsub hu), hinj⟩

end SFLean.Full.W.RESID220
