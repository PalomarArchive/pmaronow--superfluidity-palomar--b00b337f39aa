module

public import SFLean.W.CRM20.Symmetry
public import SFLean.W.CRM20.KineticFiber

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CRM20
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.ARM18

theorem insertion_scalar_properties {g : Geometry}
    (hdomain : SFLean.Full.Contrib.CRM.DomainAt g)
    {r : ℝ} {w : Orbital} {j : ℕ} (u : Jet g j)
    (hr : 0 < r) (hw : orbitalValid g w)
    (hu : u ∈ formDomain g r j univ false)
    (hmass : ∀ᵐ X ∂configLaw g j,
      u.1 X ≠ 0 → 3/4 ≤ fiberMass g r w X) :
    ∃ v ∈ formDomain g r (j+1) univ false,
      insertionRelation r w u v ∧ ‖v.1‖ = ‖u.1‖ ∧
      (∀ᵐ X ∂configLaw g j,
        Integrable (fun y => ‖v.1 (Fin.cons y X)‖^2) (pointLaw g) ∧
        (∫ y, ‖v.1 (Fin.cons y X)‖^2 ∂pointLaw g) = ‖u.1 X‖^2) ∧
      ((∀ π : Equiv.Perm (Fin j),
          (fun X => u.1 (fun i => X (π i))) =ᵐ[configLaw g j] u.1) →
        ∀ π : Equiv.Perm (Fin j),
          (fun Y => v.1 (Fin.cons (Y 0) (fun i => Fin.tail Y (π i))))
            =ᵐ[configLaw g (j+1)] v.1) := by
  obtain ⟨v, hv, hrel⟩ := hdomain r w j u hr hw hu hmass
  have hmarg := insertion_marginal hw hrel hmass
  exact ⟨v, hv, hrel, insertion_norm_of_marginal (hmarg.mono fun _ h => h.2),
    hmarg, insertion_old_symmetry hrel⟩

theorem NormalizedInsertionStatement_holds :
    SFLean.Full.Contrib.CRM.NormalizedInsertionStatement := by
  intro g hg hdomain C _hC hmass hgradient r w j k u hr hw hsmall hu hocc
  have hm : ∀ᵐ X ∂configLaw g j,
      u.1 X ≠ 0 → 3/4 ≤ fiberMass g r w X := by
    filter_upwards [hocc] with X hX hnonzero
    exact (hmass r w hr hw j k hsmall X (hX hnonzero)).2
  obtain ⟨v, hv, hrel, hnorm, hmarg, hsym⟩ :=
    insertion_scalar_properties hdomain u hr hw hu hm
  refine ⟨v, hv, hrel, hnorm, ?_, hmarg, hsym⟩
  have hreg : ∀ᵐ X ∂configLaw g j, u.1 X ≠ 0 →
      (∀ᵐ y ∂pointLaw g, DifferentiableAt ℝ
        (fun Y : Config (j+1) =>
          (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ)) (Fin.cons y X)) ∧
      (∀ p : Direction (j+1), Integrable (fun y =>
        ‖derivative (j+1) (fun Y =>
          (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ))
          p (Fin.cons y X)‖^2) (pointLaw g)) := by
    filter_upwards [hgradient r w hr hw j k hsmall, hocc] with X hgrad hX hnonzero
    exact ⟨(hgrad (hX hnonzero)).2.2.1, (hgrad (hX hnonzero)).2.2.2.1⟩
  apply kinetic_bound_of_fiber_identity (kinetic_fiber_identity hg hr hw hu hv hrel hm hreg)
  filter_upwards [hgradient r w hr hw j k hsmall, hocc] with X hgrad hX hnonzero
  exact (hgrad (hX hnonzero)).2.2.2.2

end SFLean.Full.W.CRM20
