module

public import SFLean.W.ARM1801.Algebra
public import SFLean.W.ARM1801.Cancellation

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.ARM1801

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ARM1801 SFLean.Full.Contrib.ARM18

theorem fiber_identity_on_mass {L : OAI.HardSphere.Length} {r : ℝ} {w : Orbital}
    {j : ℕ} {u : Jet (.torus L) j} {v : Jet (.torus L) (j+1)}
    (hw : orbitalValid (.torus L) w) {K : ℝ≥0}
    (hK : LipschitzWith K (insertionMultiplier (j := j) (.torus L) r w))
    (X : Config j) (hm : 3/4 ≤ fiberMass (.torus L) r w X)
    (hp : ∀ᵐ y ∂pointLaw (.torus L),
      (∀ c : Fin 3, v.2 (0,c) (Fin.cons y X) = u.1 X *
        derivative (j+1) (insertionMultiplier (.torus L) r w) (0,c) (Fin.cons y X)) ∧
      (∀ q : Direction j, v.2 (q.1.succ,q.2) (Fin.cons y X) =
        (normalizedOrbital (.torus L) r w X y : ℂ) * u.2 q X + u.1 X *
          derivative (j+1) (insertionMultiplier (.torus L) r w) (q.1.succ,q.2)
            (Fin.cons y X)))
    (hreg : u.1 X ≠ 0 →
      (∀ᵐ y ∂pointLaw (.torus L), DifferentiableAt ℝ
        (insertionMultiplier (.torus L) r w) (Fin.cons y X)) ∧
      (∀ p : Direction (j+1), Integrable (fun y =>
        ‖derivative (j+1) (insertionMultiplier (.torus L) r w) p (Fin.cons y X)‖^2)
        (pointLaw (.torus L)))) :
    fiberKinetic v X = pointKinetic u X + ‖u.1 X‖^2 * orbitalFiberEnergy (.torus L) r w X := by
  have hunit := SFLean.Full.W.THW036.normalizedOrbital_sq_integral_eq_one
    (.torus L) r w X hm
  have hnew (c : Fin 3) :
      (∫ y, ‖v.2 (0,c) (Fin.cons y X)‖^2 ∂pointLaw (.torus L)) = ‖u.1 X‖^2 *
        ∫ y, ‖derivative (j+1) (insertionMultiplier (.torus L) r w) (0,c)
          (Fin.cons y X)‖^2 ∂pointLaw (.torus L) := by
    rw [integral_congr_ae (hp.mono fun _ hy => congrArg (fun z : ℂ => ‖z‖^2) (hy.1 c))]
    simp_rw [norm_mul, mul_pow]
    exact integral_const_mul _ _
  have hold (q : Direction j) :
      (∫ y, ‖v.2 (q.1.succ,q.2) (Fin.cons y X)‖^2 ∂pointLaw (.torus L)) =
        ‖u.2 q X‖^2 + ‖u.1 X‖^2 * ∫ y,
          ‖derivative (j+1) (insertionMultiplier (.torus L) r w) (q.1.succ,q.2)
            (Fin.cons y X)‖^2 ∂pointLaw (.torus L) := by
    rw [integral_congr_ae (hp.mono fun _ hy => congrArg (fun z : ℂ => ‖z‖^2) (hy.2 q))]
    by_cases hz : u.1 X = 0
    · simpa [hz] using scalar_coordinate_energy (pointLaw (.torus L))
        (normalizedOrbital (.torus L) r w X) (u.2 q X) hunit
    · obtain ⟨hdf, hi⟩ := hreg hz
      exact old_coordinate_energy _ _ _ _ _
        (SFLean.Full.W.THW036.normalizedOrbital_sq_integrable (.torus L) r w hw X) hunit
        (multiplier_derivative_memLp X _ (hi _))
        (multiplier_cross_integrable hw X _ (hi _))
        (normalized_fiber_cancellation hw hK X hm hdf hi q)
  unfold fiberKinetic pointKinetic orbitalFiberEnergy
  change (∑ p : Direction (j+1), ∫ y, ‖v.2 p (Fin.cons y X)‖^2 ∂pointLaw (.torus L)) =
    (∑ q : Direction j, ‖u.2 q X‖^2) + ‖u.1 X‖^2 *
      ∑ p : Direction (j+1), ∫ y,
        ‖derivative (j+1) (insertionMultiplier (.torus L) r w) p (Fin.cons y X)‖^2
          ∂pointLaw (.torus L)
  rw [sum_directions]
  simp_rw [hnew, hold]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_directions]
  ring

theorem KineticFiberIdentityStatement_of_residuals
    (hprod : InsertionGradientRuleStatement)
    (hlip : NormalizedMultiplierLipschitzStatement) : KineticFiberIdentityStatement := by
  intro L hL r w j u v hr hw hu hv hrel hm hreg
  letI := SFLean.Full.W.ARM18.torusPointFinite L
  letI := SFLean.Full.W.ARM18.torusConfigFinite L j
  obtain ⟨K, hK⟩ := hlip L r w j hr hw
  have hp := Measure.ae_ae_of_ae_prod
    ((SFLean.Full.W.ARM18.insertion_preserving L j).quasiMeasurePreserving.ae
      (hprod L hL r w j u v hr hw hu hv hrel))
  simp only [SFLean.Full.W.ARM18.insertionEquiv_apply, Fin.tail_cons, Fin.cons_zero,
    insertionMultiplier] at hp
  filter_upwards [hp, hm, hreg, old_gradient_zero_below_mass hw hu hm]
    with X hpx hmx hregx hlow
  by_cases hmass : 3/4 ≤ fiberMass (.torus L) r w X
  · exact fiber_identity_on_mass hw hK X hmass hpx hregx
  · have hlt : fiberMass (.torus L) r w X < 3/4 := lt_of_not_ge hmass
    have hz : u.1 X = 0 := by
      by_contra hnonzero
      exact hmass (hmx hnonzero)
    have hzero : ∀ᵐ y ∂pointLaw (.torus L), ∀ p : Direction (j+1),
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

end SFLean.Full.W.ARM1801
