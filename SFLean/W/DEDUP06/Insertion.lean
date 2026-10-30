module

public import SFLean.W.DEDUP06.Symmetry
public import SFLean.W.DEDUP06.Kinetic

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP06

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.DEDUP
open SFLean.Full.Contrib.DEDUP06

theorem insertion_scalar_properties {g : Geometry} (hdomain : DomainAt g)
    {r : ℝ} {w : Orbital} {j : ℕ} (u : Jet g j)
    (hr : 0 < r) (hw : orbitalValid g w)
    (hu : u ∈ formDomain g r j univ false)
    (hmass : ∀ᵐ X ∂configLaw g j, u.1 X ≠ 0 → 3/4 ≤ fiberMass g r w X) :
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

theorem NormalizedInsertionAssemblyStatement_of_differential
    (hproduct : InsertionProductRuleStatement)
    (horthogonal : NormalizationOrthogonalityStatement) :
    SFLean.Full.Contrib.DEDUP.NormalizedInsertionAssemblyStatement := by
  intro g hg C _hC hmass hgradient hdomain r w j k u hr hw hsmall hu hocc
  have hm : ∀ᵐ X ∂configLaw g j, u.1 X ≠ 0 → 3/4 ≤ fiberMass g r w X := by
    filter_upwards [hocc] with X hX hnonzero
    exact (hmass r w hr hw j k hsmall X (hX hnonzero)).2
  obtain ⟨v, hv, hrel, hnorm, hmarg, hsym⟩ :=
    insertion_scalar_properties hdomain u hr hw hu hm
  refine ⟨v, hv, hrel, hnorm, ?_, hmarg, hsym⟩
  apply kinetic_bound_of_fiber_bound (C * (w.cost + w.bound*k*r))
  have hp := ae_cons (hproduct g hg r w j u v hr hw hu hv hrel)
  filter_upwards [hp, horthogonal g hg r w hr hw j,
    hgradient r w hr hw j k hsmall, hocc, hm] with X hprod ho hgrad hX hmassX
  by_cases hz : u.1 X = 0
  · have hnew (c : Fin 3) : (∫ y, ‖v.2 (0,c) (Fin.cons y X)‖^2 ∂pointLaw g) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hprod] with y hy
      simp only [Fin.tail_cons] at hy
      simp [hy.1 c, hz]
    have hold (q : Direction j) :
        (∫ y, ‖v.2 (q.1.succ,q.2) (Fin.cons y X)‖^2 ∂pointLaw g) ≤ ‖u.2 q X‖^2 := by
      calc
        _ = (∫ y, normalizedOrbital g r w X y ^ 2 ∂pointLaw g) * ‖u.2 q X‖^2 := by
          rw [← integral_mul_const]
          apply integral_congr_ae
          filter_upwards [hprod] with y hy
          simp only [Fin.tail_cons] at hy
          simp [hy.2 q, hz, multiplier, mul_pow, Complex.norm_real,
            Real.norm_eq_abs, sq_abs]
        _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _)
          (normalizedOrbital_mass_bound r w hw X).2
    have hb : SFLean.Full.Contrib.ARM18.fiberKinetic v X ≤
        SFLean.Full.Contrib.ARM18.pointKinetic u X := by
      dsimp only [SFLean.Full.Contrib.ARM18.fiberKinetic, SFLean.Full.Contrib.ARM18.pointKinetic]
      rw [sum_directions]
      simp_rw [hnew]
      simpa using Finset.sum_le_sum (fun q _ => hold q)
    simpa [hz] using hb
  · have hb := fiber_energy_bound hw u v X (by
      simpa only [multiplier, Fin.tail_cons, Fin.cons_zero] using hprod)
      (hgrad (hX hz)).2.2.2.1 (ho (hmassX hz))
    apply hb.trans
    apply add_le_add le_rfl
    exact (mul_le_mul_of_nonneg_left ((hgrad (hX hz)).2.2.2.2) (sq_nonneg _)).trans_eq
      (mul_comm _ _)

end SFLean.Full.W.DEDUP06
