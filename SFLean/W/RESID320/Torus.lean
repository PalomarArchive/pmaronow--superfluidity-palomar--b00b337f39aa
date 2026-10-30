module

public import SFLean.W.RESID320.TorusTests

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID320
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007
open SFLean.Full.Operators.Fix.Reuse.OPW011

theorem torus_local_infinite (L : OAI.HardSphere.Length) (O : Set Point)
    (hne : ∃ v ∈ formDomain (.torus L) 0 1 O true, v ≠ 0) :
    SFLean.Full.Operators.InfiniteFormDimensionStatement
      (localHilbertForm (.torus L) O : Set (HilbertJet (.torus L) 1)) := by
  classical
  obtain ⟨u, ⟨f, hf, hp, hc, hs, hb, hl, hd, hu⟩, hu0⟩ :=
    exists_nonzero_core (.torus L) O hne
  have hfn : ∃ X, f X ≠ 0 := by
    by_contra h
    have hz : f = 0 := funext fun X => by simpa using not_exists.mp h X
    subst f
    rw [hu] at hu0
    exact hu0 hl.toLp_zero
  let F : OAI.HardSphere.Configuration 1 L → ℂ := f ∘ OAI.HardSphere.representative 1 L
  have hdesc : (F ∘ OAI.HardSphere.project 1 L) = f :=
    funext (THW003.periodic_descent hp)
  have hF : Continuous F := OAI.HardSphere.continuous_of_continuous_lift
    (by rw [← hdesc] at hf; exact hf.continuous)
  let V := Function.support F
  have hV : IsOpen V := isOpen_ne_fun hF continuous_const
  have hVne : V.Nonempty := by
    obtain ⟨X, hX⟩ := hfn
    refine ⟨OAI.HardSphere.project 1 L X, ?_⟩
    change F (OAI.HardSphere.project 1 L X) ≠ 0
    simpa only [← Function.comp_apply (f := F), hdesc] using hX
  intro k
  obtain ⟨x, w, hwV, hwx⟩ := torus_open_interpolating L V hV hVne (k + 1)
  let J : smoothFunctions 1 L 0 →ₗ[ℂ] HilbertJet (.torus L) 1 :=
    (ARM03.operatorJet 1 L).toLinearMap.comp (jetLinearMap 1 L 0)
  have hJ : Function.Injective J := by
    intro f g he
    exact scalar_testJet_injective 1 L 0
      (congrArg SFLean.Full.Operators.scalar ((ARM03.operatorJet 1 L).injective he))
  have hwlocal (i : Fin (k+1)) : J (w i) ∈ localHilbertForm (.torus L) O := by
    change jetEquiv (.torus L) 1 (J (w i)) ∈ formDomain (.torus L) 0 1 O true
    apply subset_closure
    apply torus_testJet_local
    intro X hX
    have hq := hwV i (tsupport_comp_subset_preimage (w i).val
      (OAI.HardSphere.continuous_project 1 L) hX)
    have hfx : f X ≠ 0 := by
      change F (OAI.HardSphere.project 1 L X) ≠ 0 at hq
      simpa only [← Function.comp_apply (f := F), hdesc] using hq
    exact hs (subset_tsupport f hfx)
  have hli : LinearIndependent ℂ (fun i => J (w i)) :=
    (interpolating_independent x w hwx).map' J (LinearMap.ker_eq_bot.mpr hJ)
  let E : Submodule ℂ (HilbertJet (.torus L) 1) :=
    Submodule.span ℂ (range (fun i => J (w i)))
  have hinc : (E : Set (HilbertJet (.torus L) 1)) ⊆ localHilbertForm (.torus L) O := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hwlocal i
  refine ⟨E, FiniteDimensional.span_of_finite ℂ (finite_range _), ?_, hinc, ?_⟩
  · simpa [E] using finrank_span_eq_card hli
  · intro u hu v hv he
    apply (jetEquiv (.torus L) 1).injective
    exact THX001.form_scalar_injOn (.torus L) 0 1 O true (hinc hu) (hinc hv) he

end SFLean.Full.W.RESID320
