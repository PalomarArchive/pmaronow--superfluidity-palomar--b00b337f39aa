module

public import SFLean.W.DEDUP04.Motion
public import SFLean.W.THW008.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.DEDUP04
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.DEDUP04
open SFLean.Full.Thermal.Spatial SFLean.Full.W.THW036
open SFLean.Full.W.F2TA001

def jointCutoff (g : Geometry) (r : ℝ) (j : ℕ) (Y : Config (j+1)) : ℝ :=
  minimumCutoff g r (Fin.tail Y) (Y 0)

theorem distance_joint_variation {j : ℕ} (g : Geometry) (Y Z : Config (j+1)) (i : Fin j) :
    |distance g (Y 0) (Y i.succ)-distance g (Z 0) (Z i.succ)| ≤ 6*‖Y-Z‖ := by
  have hc (g : Geometry) (x z : Point) : distance g x z = distance g z x := by
    cases g with
    | torus L => simp [distance, OAI.HardSphere.torusDistance, dist_comm]
    | container U =>
      apply congrArg Real.sqrt
      apply Finset.sum_congr rfl
      intro c _
      ring
  have h1 := distance_variation g (Y i.succ) (Y 0) (Z 0)
  have h2 := distance_variation g (Z 0) (Y i.succ) (Z i.succ)
  rw [hc g (Y i.succ) (Y 0), hc g (Y i.succ) (Z 0)] at h1
  have hsum := abs_sub_le (distance g (Y 0) (Y i.succ))
    (distance g (Z 0) (Y i.succ)) (distance g (Z 0) (Z i.succ))
  have h0 := norm_le_pi_norm (Y-Z) 0
  have hi := norm_le_pi_norm (Y-Z) i.succ
  change ‖Y 0-Z 0‖ ≤ ‖Y-Z‖ at h0
  change ‖Y i.succ-Z i.succ‖ ≤ ‖Y-Z‖ at hi
  linarith

theorem jointCutoff_lipschitz (g : Geometry) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    LipschitzWith ⟨12/r, by positivity⟩ (jointCutoff g r j) := by
  unfold jointCutoff
  simp_rw [minimumCutoff_eq_inf']
  apply finite_minimum_lipschitz
  intro i
  cases i with
  | none =>
    change LipschitzWith _ (fun _ : Config (j+1) => (1 : ℝ))
    apply LipschitzWith.of_dist_le_mul
    intro X Z
    simp only [dist_self]
    change 0 ≤ (12/r)*dist X Z
    positivity
  | some i =>
    apply LipschitzWith.of_dist_le_mul
    intro Y Z
    have hc := (cutoff_lipschitz hr).dist_le_mul
      (distance g (Y 0) (Y i.succ)) (distance g (Z 0) (Z i.succ))
    rw [Real.dist_eq] at hc
    rw [Real.dist_eq] at hc
    change |insertionCutoff r (distance g (Y 0) (Y i.succ)) -
      insertionCutoff r (distance g (Z 0) (Z i.succ))| ≤ (12/r)*dist Y Z
    calc
      _ ≤ (2/r) * |distance g (Y 0) (Y i.succ)-distance g (Z 0) (Z i.succ)| := hc
      _ ≤ (2/r) * (6*‖Y-Z‖) := mul_le_mul_of_nonneg_left
        (distance_joint_variation g Y Z i) (by positivity)
      _ = _ := by rw [dist_eq_norm]; ring

theorem config_norm_le_flat (j : ℕ) (Y : Config j) : ‖Y‖ ≤ ‖flattenConfig j Y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro c
  exact PiLp.norm_apply_le (flattenConfig j Y) (i,c)

theorem jointCutoff_flat_lipschitz (g : Geometry) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    LipschitzWith ⟨12/r, by positivity⟩
      (jointCutoff g r j ∘ (flattenConfig (j+1)).symm) := by
  apply LipschitzWith.of_dist_le_mul
  intro Y Z
  have h := (jointCutoff_lipschitz g hr j).dist_le_mul
    ((flattenConfig (j+1)).symm Y) ((flattenConfig (j+1)).symm Z)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  rw [dist_eq_norm, dist_eq_norm]
  simpa only [map_sub, ContinuousLinearEquiv.apply_symm_apply] using
    config_norm_le_flat (j+1) ((flattenConfig (j+1)).symm Y - (flattenConfig (j+1)).symm Z)

theorem jointCutoff_gradient_bound (g : Geometry) {r : ℝ} (hr : 0 < r) (j : ℕ)
    (Y : Config (j+1)) (hd : DifferentiableAt ℝ (jointCutoff g r j) Y) :
    gradientSq (jointCutoff g r j) Y ≤ (12/r)^2 := by
  rw [gradientSq_eq_dual Y hd]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2
    (norm_fderiv_le_of_lipschitz ℝ (jointCutoff_flat_lipschitz g hr j))

theorem ae_cons {j : ℕ} (g : Geometry) {P : Config (j+1) → Prop}
    (h : ∀ᵐ Y ∂configLaw g (j+1), P Y) :
    ∀ᵐ X ∂configLaw g j, ∀ᵐ y ∂pointLaw g, P (Fin.cons y X) := by
  let := SFLean.Full.W.THW008.pointLaw_sigmaFinite g
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g j
  have hcons : MeasurePreserving (fun z : Point × Config j => Fin.cons z.1 z.2)
      ((pointLaw g).prod (configLaw g j)) (configLaw g (j+1)) := by
    convert (measurePreserving_piFinSuccAbove (fun _ : Fin (j+1) => pointLaw g) 0).symm using 1
    · funext z i
      cases i using Fin.cases <;> simp [MeasurableEquiv.piFinSuccAbove]
    · rfl
    · rfl
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := configLaw g j) (ν := pointLaw g)).quasiMeasurePreserving.ae
      (hcons.quasiMeasurePreserving.ae h))

theorem jointCutoff_ae_fiber_differentiable (g : Geometry) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    ∀ᵐ X ∂configLaw g j, ∀ᵐ y ∂pointLaw g,
      DifferentiableAt ℝ (jointCutoff g r j) (Fin.cons y X) :=
  ae_cons g (lipschitz_ae_differentiable (jointCutoff_lipschitz g hr j) g)

theorem rawInsertion_differentiable {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (hw : orbitalValid g w) (Y : Config (j+1))
    (hd : DifferentiableAt ℝ (jointCutoff g r j) Y) :
    DifferentiableAt ℝ (rawInsertion g r w j) Y := by
  have hw' : DifferentiableAt ℝ (fun Z : Config (j+1) => w.value (Z 0)) Y :=
    (hw.1.differentiable (by simp)).differentiableAt.comp Y
      (differentiable_apply 0).differentiableAt
  exact hw'.mul hd

end SFLean.Full.W.DEDUP04
