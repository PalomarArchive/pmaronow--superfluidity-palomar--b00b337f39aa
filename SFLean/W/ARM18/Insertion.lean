module

public import SFLean.W.ARM18.Symmetry
public import SFLean.W.ARM18.Kinetic

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM18

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ARM18

theorem insertion_scalar_properties
    (hdomain : SFLean.Full.Contrib.ARM.InsertionDomainStatement)
    {L : OAI.HardSphere.Length} (hL : geometryValid (.torus L))
    {r : ℝ} {w : Orbital} {j : ℕ} (u : Jet (.torus L) j)
    (hr : 0 < r) (hw : orbitalValid (.torus L) w)
    (hu : u ∈ formDomain (.torus L) r j univ false)
    (hmass : ∀ᵐ X ∂configLaw (.torus L) j,
      u.1 X ≠ 0 → 3/4 ≤ fiberMass (.torus L) r w X) :
    ∃ v ∈ formDomain (.torus L) r (j+1) univ false,
      insertionRelation r w u v ∧ ‖v.1‖ = ‖u.1‖ ∧
      (∀ᵐ X ∂configLaw (.torus L) j,
        Integrable (fun y => ‖v.1 (Fin.cons y X)‖^2) (pointLaw (.torus L)) ∧
        (∫ y, ‖v.1 (Fin.cons y X)‖^2 ∂pointLaw (.torus L)) = ‖u.1 X‖^2) ∧
      ((∀ π : Equiv.Perm (Fin j),
          (fun X => u.1 (fun i => X (π i))) =ᵐ[configLaw (.torus L) j] u.1) →
        ∀ π : Equiv.Perm (Fin j),
          (fun Y => v.1 (Fin.cons (Y 0) (fun i => Fin.tail Y (π i))))
            =ᵐ[configLaw (.torus L) (j+1)] v.1) := by
  obtain ⟨v, hv, hrel⟩ := hdomain L hL r w j u hr hw hu hmass
  have hmarg := insertion_marginal hw hrel hmass
  exact ⟨v, hv, hrel, insertion_norm_of_marginal (hmarg.mono fun _ h => h.2),
    hmarg, insertion_old_symmetry hrel⟩

theorem NormalizedInsertionStatement_of_fiberIdentity
    (hidentity : KineticFiberIdentityStatement) :
    SFLean.Full.Contrib.ARM.NormalizedInsertionStatement := by
  intro hdomain C _hC hmass hgradient L hL r w j k u hr hw hsmall hu hocc
  have hm : ∀ᵐ X ∂configLaw (.torus L) j,
      u.1 X ≠ 0 → 3/4 ≤ fiberMass (.torus L) r w X := by
    filter_upwards [hocc] with X hX hnonzero
    exact (hmass L hL r w hr hw j k hsmall X (hX hnonzero)).2
  obtain ⟨v, hv, hrel, hnorm, hmarg, hsym⟩ :=
    insertion_scalar_properties hdomain hL u hr hw hu hm
  refine ⟨v, hv, hrel, hnorm, ?_, hmarg, hsym⟩
  have hreg : ∀ᵐ X ∂configLaw (.torus L) j, u.1 X ≠ 0 →
      (∀ᵐ y ∂pointLaw (.torus L), DifferentiableAt ℝ
        (fun Y : Config (j+1) =>
          (normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ)) (Fin.cons y X)) ∧
      (∀ p : Direction (j+1), Integrable (fun y =>
        ‖derivative (j+1) (fun Y =>
          (normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ))
          p (Fin.cons y X)‖^2) (pointLaw (.torus L))) := by
    filter_upwards [hgradient L hL r w hr hw j k hsmall, hocc] with X hgrad hX hnonzero
    exact ⟨(hgrad (hX hnonzero)).2.2.1, (hgrad (hX hnonzero)).2.2.2.1⟩
  apply kinetic_bound_of_fiber_identity
    (hidentity L hL r w j u v hr hw hu hv hrel hm hreg)
  filter_upwards [hgradient L hL r w hr hw j k hsmall, hocc] with X hgrad hX hnonzero
  exact (hgrad (hX hnonzero)).2.2.2.2

end SFLean.Full.W.ARM18
