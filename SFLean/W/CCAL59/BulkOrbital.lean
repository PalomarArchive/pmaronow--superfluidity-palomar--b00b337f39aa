module

public import SFLean.W.CCAL.Model
public import SFLean.W.CFD.Orbital

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL59
open SFLean.Full.Contrib.CCAL
open SFLean.Full.Challenge.V2.Stiffness
open Paths
open SFLean.Full.Thermal.Energy

theorem container_size (U : Set R3) (hU : IsOpen U) :
    size (.container (pointEquiv ⁻¹' U)) = shapeVolume U := by
  change (euclideanLaw (pointEquiv ⁻¹' U)).toReal = (euclideanLebesgue U).toReal
  rw [CCAL.point_measurePreserving.measure_preimage hU.measurableSet.nullMeasurableSet]

theorem point_equiv_eq :
    (pointEquiv : Point → R3) = SFLean.Full.Contrib.CFD.pointEquiv := rfl

theorem normalized_cutoff_valid (U : Set R3) (g : R3 → ℝ)
    (hg : BulkCutoff U g) :
    orbitalValid (.container (SFLean.Full.Contrib.CFD.pointEquiv ⁻¹' U))
      (CFD.cutoffOrbital g (∫ x, g x ^ 2 ∂euclideanLebesgue)) := by
  let m := ∫ x, g x ^ 2 ∂euclideanLebesgue
  have hm : 0 < m := hg.2.2.2.2.2.2.1
  have hd : Differentiable ℝ g := hg.1.differentiable (by simp)
  have hpull : Integrable (fun x => CFD.pullCutoff g x ^ 2) euclideanLaw :=
    CFD.point_preserving.integrable_comp_of_integrable hg.2.2.2.2.1
  have hmass : (∫ x, CFD.pullCutoff g x ^ 2 ∂euclideanLaw) = m :=
    CFD.point_preserving.integral_comp' (fun x => g x ^ 2)
  have hgrad : Integrable (fun x => ‖fderiv ℝ g (SFLean.Full.Contrib.CFD.pointEquiv x)‖ ^ 2)
      euclideanLaw := CFD.point_preserving.integrable_comp_of_integrable hg.2.2.2.2.2.1
  have hgradmass : (∫ x, ‖fderiv ℝ g (SFLean.Full.Contrib.CFD.pointEquiv x)‖ ^ 2 ∂euclideanLaw) =
      ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂euclideanLebesgue :=
    CFD.point_preserving.integral_comp' (fun x => ‖fderiv ℝ g x‖ ^ 2)
  change orbitalValid (.container (SFLean.Full.Contrib.CFD.pointEquiv ⁻¹' U)) (CFD.cutoffOrbital g m)
  refine ⟨(hg.1.comp PiLp.contDiff_toLp).div_const _, ?_, ?_, ?_,
    inv_nonneg.mpr hm.le, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have hc : HasCompactSupport (CFD.pullCutoff g) := hg.2.1.comp_homeomorph
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph
      apply hc.of_isClosed_subset isClosed_closure
      apply closure_mono
      intro x hx
      change CFD.pullCutoff g x ≠ 0
      intro hx0
      exact hx (by simp [CFD.cutoffOrbital, hx0])
    · simp only [CFD.cutoffOrbital, div_eq_mul_inv]
      exact tsupport_mul_subset_left.trans
        ((tsupport_comp_subset_preimage g (PiLp.continuous_toLp 2 _)).trans
          (preimage_mono hg.2.2.1))
  · change Integrable (fun x => (CFD.pullCutoff g x / Real.sqrt m) ^ 2) euclideanLaw
    simpa only [div_pow, Real.sq_sqrt hm.le] using hpull.div_const m
  · change (∫ x, (CFD.pullCutoff g x / Real.sqrt m) ^ 2 ∂euclideanLaw) = 1
    simp_rw [div_pow, Real.sq_sqrt hm.le]
    rw [integral_div, hmass, div_self hm.ne']
  · intro x
    change (CFD.pullCutoff g x / Real.sqrt m) ^ 2 ≤ m⁻¹
    rw [div_pow, Real.sq_sqrt hm.le]
    exact (div_le_iff₀ hm).mpr (by
      rw [inv_mul_cancel₀ hm.ne']
      exact pow_le_one₀ (hg.2.2.2.1 _).1 (hg.2.2.2.1 _).2)
  · change Integrable (orbitalGradient (CFD.cutoffOrbital g m)) euclideanLaw
    rw [show orbitalGradient (CFD.cutoffOrbital g m) =
      (fun x => ‖fderiv ℝ g (SFLean.Full.Contrib.CFD.pointEquiv x)‖ ^ 2 / m) from
        funext (CFD.cutoffOrbital_gradient g hd m hm)]
    exact hgrad.div_const m
  · change (∫ x, orbitalGradient (CFD.cutoffOrbital g m) x ∂euclideanLaw) ≤ cutoffEnergy g
    simp_rw [CFD.cutoffOrbital_gradient g hd m hm]
    rw [integral_div]
    exact (congrArg (fun a : ℝ => a / m) hgradmass).le

theorem BulkOrbitalNormalizationStatement_holds :
    SFLean.Full.Contrib.CCAL.BulkOrbitalNormalizationStatement := by
  intro U g hopen hbounded hnonempty hg he
  let m := ∫ x, g x ^ 2 ∂euclideanLebesgue
  have hm : 0 < m := hg.2.2.2.2.2.2.1
  have hsize : 0 < size (.container (pointEquiv ⁻¹' U)) := by
    rw [container_size U hopen]
    let : Measure.IsAddHaarMeasure euclideanLebesgue := by
      unfold euclideanLebesgue
      infer_instance
    exact ENNReal.toReal_pos (hopen.measure_pos euclideanLebesgue hnonempty).ne'
      hbounded.measure_lt_top.ne
  have hvol : size (.container (pointEquiv ⁻¹' U)) / 2 ≤ m := by
    rw [container_size U hopen]
    exact hg.2.2.2.2.2.2.2
  have hv := normalized_cutoff_valid U g hg
  rw [← point_equiv_eq] at hv
  refine ⟨CFD.cutoffOrbital g m, rfl, hv, ?_, he⟩
  change m⁻¹ ≤ 2 / size (.container (pointEquiv ⁻¹' U))
  apply (le_div_iff₀ hsize).mpr
  calc
    _ = size (.container (pointEquiv ⁻¹' U)) / m := by ring
    _ ≤ 2 := (div_le_iff₀ hm).mpr (by linarith)

end SFLean.Full.W.CCAL59
