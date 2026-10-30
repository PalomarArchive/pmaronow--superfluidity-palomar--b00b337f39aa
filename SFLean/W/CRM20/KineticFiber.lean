module

public import SFLean.W.ARM1801.Algebra
public import SFLean.W.CRM20.Cancellation
public import SFLean.W.CRM20.ContainerRule
public import SFLean.W.CRM20.Kinetic
public import SFLean.W.ARM1801.GradientRule

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.CRM20

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ARM1801 SFLean.Full.Contrib.ARM18
open SFLean.Full.W.ARM1801 (sum_directions old_coordinate_energy scalar_coordinate_energy)

theorem fiber_identity_on_mass {g : Geometry} {r : ℝ} {w : Orbital}
    {j : ℕ} {u : Jet g j} {v : Jet g (j+1)}
    (hw : orbitalValid g w) {K : ℝ≥0}
    (hK : LipschitzWith K (insertionMultiplier (j := j) g r w))
    (X : Config j) (hm : 3/4 ≤ fiberMass g r w X)
    (hp : ∀ᵐ y ∂pointLaw g,
      (∀ c : Fin 3, v.2 (0,c) (Fin.cons y X) = u.1 X *
        derivative (j+1) (insertionMultiplier g r w) (0,c) (Fin.cons y X)) ∧
      (∀ q : Direction j, v.2 (q.1.succ,q.2) (Fin.cons y X) =
        (normalizedOrbital g r w X y : ℂ) * u.2 q X + u.1 X *
          derivative (j+1) (insertionMultiplier g r w) (q.1.succ,q.2)
            (Fin.cons y X)))
    (hreg : u.1 X ≠ 0 →
      (∀ᵐ y ∂pointLaw g, DifferentiableAt ℝ
        (insertionMultiplier g r w) (Fin.cons y X)) ∧
      (∀ p : Direction (j+1), Integrable (fun y =>
        ‖derivative (j+1) (insertionMultiplier g r w) p (Fin.cons y X)‖^2)
        (pointLaw g))) :
    fiberKinetic v X = pointKinetic u X + ‖u.1 X‖^2 * orbitalFiberEnergy g r w X := by
  have hunit := SFLean.Full.W.THW036.normalizedOrbital_sq_integral_eq_one
    g r w X hm
  have hnew (c : Fin 3) :
      (∫ y, ‖v.2 (0,c) (Fin.cons y X)‖^2 ∂pointLaw g) = ‖u.1 X‖^2 *
        ∫ y, ‖derivative (j+1) (insertionMultiplier g r w) (0,c)
          (Fin.cons y X)‖^2 ∂pointLaw g := by
    rw [integral_congr_ae (hp.mono fun _ hy => congrArg (fun z : ℂ => ‖z‖^2) (hy.1 c))]
    simp_rw [norm_mul, mul_pow]
    exact integral_const_mul _ _
  have hold (q : Direction j) :
      (∫ y, ‖v.2 (q.1.succ,q.2) (Fin.cons y X)‖^2 ∂pointLaw g) =
        ‖u.2 q X‖^2 + ‖u.1 X‖^2 * ∫ y,
          ‖derivative (j+1) (insertionMultiplier g r w) (q.1.succ,q.2)
            (Fin.cons y X)‖^2 ∂pointLaw g := by
    rw [integral_congr_ae (hp.mono fun _ hy => congrArg (fun z : ℂ => ‖z‖^2) (hy.2 q))]
    by_cases hz : u.1 X = 0
    · simpa [hz] using scalar_coordinate_energy (pointLaw g)
        (normalizedOrbital g r w X) (u.2 q X) hunit
    · obtain ⟨hdf, hi⟩ := hreg hz
      exact old_coordinate_energy _ _ _ _ _
        (SFLean.Full.W.THW036.normalizedOrbital_sq_integrable g r w hw X) hunit
        (multiplier_derivative_memLp X _ (hi _))
        (multiplier_cross_integrable hw X _ (hi _))
        (normalized_fiber_cancellation hw hK X hm hdf hi q)
  unfold fiberKinetic pointKinetic orbitalFiberEnergy
  change (∑ p : Direction (j+1), ∫ y, ‖v.2 p (Fin.cons y X)‖^2 ∂pointLaw g) =
    (∑ q : Direction j, ‖u.2 q X‖^2) + ‖u.1 X‖^2 *
      ∑ p : Direction (j+1), ∫ y,
        ‖derivative (j+1) (insertionMultiplier g r w) p (Fin.cons y X)‖^2
          ∂pointLaw g
  rw [sum_directions]
  simp_rw [hnew, hold]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_directions]
  ring

theorem old_gradient_zero_below_mass {g : Geometry} {r : ℝ} {w : Orbital}
    {j : ℕ} {u : Jet g j} (hw : orbitalValid g w)
    (hu : u ∈ formDomain g r j univ false)
    (hm : ∀ᵐ X ∂configLaw g j, u.1 X ≠ 0 → 3/4 ≤ fiberMass g r w X) :
    ∀ᵐ X ∂configLaw g j,
      fiberMass g r w X < 3/4 → ∀ p : Direction j, u.2 p X = 0 := by
  apply SFLean.Full.W.ARM1801.form_gradient_zero_on_open hu
    (isOpen_lt (SFLean.Full.W.THW036.continuous_fiberMass g r w hw) continuous_const)
  filter_upwards [hm] with X hX hlow
  by_contra hnonzero
  exact (not_lt_of_ge (hX hnonzero)) hlow

theorem insertion_gradient_rule {g : Geometry} (hg : geometryValid g)
    {r : ℝ} {w : Orbital} {j : ℕ} {u : Jet g j} {v : Jet g (j+1)}
    (hr : 0 < r) (hw : orbitalValid g w)
    (hu : u ∈ formDomain g r j univ false)
    (hv : v ∈ formDomain g r (j+1) univ false) (hrel : insertionRelation r w u v) :
    ∀ᵐ Y ∂configLaw g (j+1),
      (∀ c : Fin 3, v.2 (0,c) Y = u.1 (Fin.tail Y) *
        derivative (j+1) (insertionMultiplier g r w) (0,c) Y) ∧
      (∀ q : Direction j, v.2 (q.1.succ,q.2) Y =
        insertionMultiplier g r w Y * u.2 q (Fin.tail Y) +
          u.1 (Fin.tail Y) * derivative (j+1) (insertionMultiplier g r w) (q.1.succ,q.2) Y) := by
  cases g with
  | torus L =>
    exact SFLean.Full.W.ARM1801.InsertionGradientRuleStatement_holds L hg r w j u v
      hr hw hu hv hrel
  | container U => exact container_gradient_rule hw hu hv hrel

theorem kinetic_fiber_identity {g : Geometry} (hg : geometryValid g)
    {r : ℝ} {w : Orbital} {j : ℕ} {u : Jet g j} {v : Jet g (j+1)}
    (hr : 0 < r) (hw : orbitalValid g w)
    (hu : u ∈ formDomain g r j univ false) (hv : v ∈ formDomain g r (j+1) univ false)
    (hrel : insertionRelation r w u v)
    (hm : ∀ᵐ X ∂configLaw g j, u.1 X ≠ 0 → 3/4 ≤ fiberMass g r w X)
    (hreg : ∀ᵐ X ∂configLaw g j, u.1 X ≠ 0 →
      (∀ᵐ y ∂pointLaw g, DifferentiableAt ℝ (insertionMultiplier g r w) (Fin.cons y X)) ∧
      (∀ p : Direction (j+1), Integrable (fun y =>
        ‖derivative (j+1) (insertionMultiplier g r w) p (Fin.cons y X)‖^2) (pointLaw g))) :
    ∀ᵐ X ∂configLaw g j, fiberKinetic v X = pointKinetic u X +
      ‖u.1 X‖^2 * orbitalFiberEnergy g r w X := by
  let := SFLean.Full.W.THW079.pointLaw_sigmaFinite g
  let := SFLean.Full.W.THW079.configLaw_sigmaFinite g j
  obtain ⟨K, hK⟩ := multiplier_lipschitz hr hw j
  have hp := Measure.ae_ae_of_ae_prod
    ((insertion_preserving g j).quasiMeasurePreserving.ae
      (insertion_gradient_rule hg hr hw hu hv hrel))
  simp only [insertionEquiv_apply, Fin.tail_cons, Fin.cons_zero, insertionMultiplier] at hp
  filter_upwards [hp, hm, hreg, old_gradient_zero_below_mass hw hu hm]
    with X hpx hmx hregx hlow
  by_cases hmass : 3/4 ≤ fiberMass g r w X
  · exact fiber_identity_on_mass hw hK X hmass hpx hregx
  · have hlt : fiberMass g r w X < 3/4 := lt_of_not_ge hmass
    have hz : u.1 X = 0 := by
      by_contra hnonzero
      exact hmass (hmx hnonzero)
    have hzero : ∀ᵐ y ∂pointLaw g, ∀ p : Direction (j+1),
        v.2 p (Fin.cons y X) = 0 := by
      filter_upwards [hpx] with y hy
      rintro ⟨i,c⟩
      refine Fin.cases ?_ (fun k => ?_) i
      · simpa only [hz, zero_mul] using hy.1 c
      · simpa only [hz, hlow hlt (k,c), zero_mul, mul_zero, add_zero] using hy.2 (k,c)
    have hkin : fiberKinetic v X = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      apply integral_eq_zero_of_ae
      filter_upwards [hzero] with y hy
      simp [hy p]
    simp [hkin, pointKinetic, hlow hlt, hz]

end SFLean.Full.W.CRM20
