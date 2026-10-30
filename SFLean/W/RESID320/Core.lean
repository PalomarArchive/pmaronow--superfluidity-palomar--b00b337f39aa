module

public import SFLean.W.RESID320.Spectral
public import SFLean.W.DEDUP01.ContainerInfinite
public import SFLean.W.DEDUP01.Torus

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID320
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

theorem exists_nonzero_core (g : Geometry) (O : Set Point)
    (hne : ∃ v ∈ formDomain g 0 1 O true, v ≠ 0) :
    ∃ v ∈ smoothCore g 0 1 O true, v.1 ≠ 0 := by
  obtain ⟨v, hv, hv0⟩ := hne
  have hs : v.1 ≠ 0 := by
    intro h
    exact hv0 (THX001.form_scalar_injOn g 0 1 O true hv
      (THW005.domainSubmodule g 0 1 O true).zero_mem h)
  by_contra h
  have hc : smoothCore g 0 1 O true ⊆ {v : Jet g 1 | v.1 = 0} := by
    intro z hz
    by_contra hz0
    exact h ⟨z, hz, hz0⟩
  exact hs (closure_minimal hc (isClosed_eq continuous_fst continuous_const) hv)

theorem container_local_domain_eq (U O : Set Point) :
    formDomain (.container U) 0 1 O true =
      formDomain (.container (U ∩ O)) 0 1 univ true := by
  simp only [formDomain, smoothCore, allowed, physicalRegion, inter_univ]
  rfl

theorem container_local_infinite (U O : Set Point) (hU : IsOpen U) (hO : IsOpen O)
    (hne : ∃ v ∈ formDomain (.container U) 0 1 O true, v ≠ 0) :
    SFLean.Full.Operators.InfiniteFormDimensionStatement
      (localHilbertForm (.container U) O : Set (HilbertJet (.container U) 1)) := by
  classical
  obtain ⟨u, ⟨f, hf, hp, hc, hs, hb, hl, hd, hu⟩, hu0⟩ :=
    exists_nonzero_core (.container U) O hne
  have hfn : ∃ X, f X ≠ 0 := by
    by_contra h
    have hz : f = 0 := funext fun X => by simpa using not_exists.mp h X
    subst f
    rw [hu] at hu0
    exact hu0 hl.toLp_zero
  obtain ⟨X, hX⟩ := hfn
  have hallowed : DEDUP01.configAmbient 1 X ∈
      SFLean.Full.Operators.containerAllowed 1 (DEDUP01.ambientRegion (U ∩ O)) 0 := by
    apply (DEDUP01.configAmbient_allowed (U ∩ O) 0 1 X).mpr
    have h := hs (subset_tsupport f hX)
    exact ⟨fun i => ⟨h.1 i, mem_univ _⟩, h.2⟩
  let M := SFLean.Full.Operators.Fix.Reuse.OPW012.testFunctions 1
    (DEDUP01.ambientRegion (U ∩ O)) 0
  have hrank : Cardinal.aleph0 ≤ Module.rank ℂ M := by
    by_contra h
    exact SFLean.Full.Operators.Fix.Reuse.OPW012.testFunctions_not_finiteDimensional
      zero_lt_one (DEDUP01.ambientRegion_open (hU.inter hO)) ⟨_, hallowed⟩
      (Module.rank_lt_aleph0_iff.mp (lt_of_not_ge h))
  let J : M →ₗ[ℂ] HilbertJet (.container U) 1 :=
    (jetEquiv (.container U) 1).symm.toLinearMap.comp
      (DEDUP01.containerTestJet (U ∩ O) 0 1)
  have hJ : Function.Injective J := by
    intro f g he
    apply DEDUP01.containerTestJet_scalar_injective (U ∩ O) 0 1
    exact congrArg Prod.fst ((jetEquiv (.container U) 1).symm.injective he)
  have hJD (f : M) : J f ∈ localHilbertForm (.container U) O := by
    change jetEquiv (.container U) 1
      ((jetEquiv (.container U) 1).symm (DEDUP01.containerTestJet (U ∩ O) 0 1 f)) ∈
        formDomain (.container U) 0 1 O true
    erw [ContinuousLinearEquiv.apply_symm_apply]
    rw [container_local_domain_eq]
    exact subset_closure (DEDUP01.containerTestJet_mem f)
  intro k
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (R := ℂ) (M := M)
    ((Cardinal.natCast_lt_aleph0 (n := k + 1)).le.trans hrank)
  let V : Submodule ℂ M := Submodule.span ℂ (range v)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range v)
  let E := V.map J
  have hinc : (E : Set (HilbertJet (.container U) 1)) ⊆ localHilbertForm (.container U) O := by
    rintro _ ⟨f, _, rfl⟩
    exact hJD f
  refine ⟨E, inferInstance, ?_, hinc, ?_⟩
  · calc
      Module.finrank ℂ E = Module.finrank ℂ V :=
        (Submodule.equivMapOfInjective J hJ V).finrank_eq.symm
      _ = k + 1 := by simpa [V] using finrank_span_eq_card hv
  · intro u hu v hv he
    apply (jetEquiv (.container U) 1).injective
    exact THX001.form_scalar_injOn (.container U) 0 1 O true (hinc hu) (hinc hv) he

end SFLean.Full.W.RESID320
