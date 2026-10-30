module

public import SFLean.W.CFD.Basic
public import SFLean.Full.Contrib.CFD.Thermal
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD
open SFLean.Full.Contrib SFLean.Full.Contrib.CFD SFLean.Full.Thermal.Energy
open SFLean.Full.Challenge.V2.Stiffness

def pullCutoff (g : Defs.Paths.R3 → ℝ) : Point → ℝ := fun x => g (pointEquiv x)

theorem pullCutoff_gradient (g : Defs.Paths.R3 → ℝ) (hg : Differentiable ℝ g) (x : Point) :
    (∑ c : Fin 3, ‖fderiv ℝ (pullCutoff g) x (Pi.single c 1)‖^2) =
      ‖fderiv ℝ g (pointEquiv x)‖^2 := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hd : fderiv ℝ (pullCutoff g) x =
      (fderiv ℝ g (pointEquiv x)).comp E.toContinuousLinearMap :=
    ((hg (pointEquiv x)).hasFDerivAt.comp x E.hasFDerivAt).fderiv
  rw [hd]
  simpa [E, Real.norm_eq_abs, sq_abs, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.comp_apply] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).norm_dual (fderiv ℝ g (pointEquiv x)) |>.symm

def cutoffOrbital (g : Defs.Paths.R3 → ℝ) (m : ℝ) : Orbital :=
  ⟨fun x => pullCutoff g x / Real.sqrt m, m⁻¹, cutoffEnergy g⟩

theorem cutoffOrbital_gradient (g : Defs.Paths.R3 → ℝ) (hg : Differentiable ℝ g)
    (m : ℝ) (hm : 0 < m) (x : Point) :
    orbitalGradient (cutoffOrbital g m) x = ‖fderiv ℝ g (pointEquiv x)‖^2 / m := by
  have he : (Real.sqrt m)^2 = m := Real.sq_sqrt hm.le
  have hf : (fun x => pullCutoff g x / Real.sqrt m) = (Real.sqrt m)⁻¹ • pullCutoff g := by
    funext y
    simp [div_eq_mul_inv, mul_comm]
  unfold orbitalGradient cutoffOrbital
  dsimp only
  rw [hf]
  simp only [fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hsum := pullCutoff_gradient g hg x
  simp only [Real.norm_eq_abs, sq_abs] at hsum
  rw [← Finset.mul_sum, hsum, inv_pow, he]
  ring

theorem cutoffOrbital_valid (q : SUPC.Job) (hq : SUPC.ShapeRange q) (g : Defs.Paths.R3 → ℝ)
    (hg : BulkCutoff (SUPC.region q) g) :
    orbitalValid (energy q).geometry
      (cutoffOrbital g (∫ x, g x^2 ∂Defs.Paths.euclideanLebesgue)) ∧
    (cutoffOrbital g (∫ x, g x^2 ∂Defs.Paths.euclideanLebesgue)).bound ≤
      2/size (energy q).geometry := by
  let m := ∫ x, g x^2 ∂Defs.Paths.euclideanLebesgue
  have hm : 0 < m := hg.2.2.2.2.2.2.1
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hd : Differentiable ℝ g := hg.1.differentiable (by simp)
  have hpull : Integrable (fun x => pullCutoff g x ^ 2) euclideanLaw :=
    point_preserving.integrable_comp_of_integrable hg.2.2.2.2.1
  have hmass : (∫ x, pullCutoff g x ^ 2 ∂euclideanLaw) = m :=
    point_preserving.integral_comp' (fun x => g x^2)
  have hgrad : Integrable (fun x => ‖fderiv ℝ g (pointEquiv x)‖^2) euclideanLaw :=
    point_preserving.integrable_comp_of_integrable hg.2.2.2.2.2.1
  have hgradmass : (∫ x, ‖fderiv ℝ g (pointEquiv x)‖^2 ∂euclideanLaw) =
      ∫ x, ‖fderiv ℝ g x‖^2 ∂Defs.Paths.euclideanLebesgue :=
    point_preserving.integral_comp' (fun x => ‖fderiv ℝ g x‖^2)
  have hvol : size (energy q).geometry / 2 ≤ m := by
    rw [energy_volume]
    exact hg.2.2.2.2.2.2.2
  have hsize : 0 < size (energy q).geometry := by
    rw [energy_volume]
    exact SUPC.volume_pos q hq
  have hbound : m⁻¹ ≤ 2/size (energy q).geometry := by
    apply (le_div_iff₀ hsize).mpr
    calc
      _ = size (energy q).geometry / m := by ring
      _ ≤ 2 := (div_le_iff₀ hm).mpr (by linarith)
  refine ⟨?_, hbound⟩
  change orbitalValid (energy q).geometry (cutoffOrbital g m)
  refine ⟨(hg.1.comp PiLp.contDiff_toLp).div_const _, ?_, ?_, ?_,
    inv_nonneg.mpr hm.le, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have hc : HasCompactSupport (pullCutoff g) := hg.2.1.comp_homeomorph
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph
      apply hc.of_isClosed_subset isClosed_closure
      apply closure_mono
      intro x hx
      change pullCutoff g x ≠ 0
      intro hx0
      exact hx (by simp [cutoffOrbital, hx0])
    · simp only [cutoffOrbital, div_eq_mul_inv]
      exact tsupport_mul_subset_left.trans
        ((tsupport_comp_subset_preimage g (PiLp.continuous_toLp 2 _)).trans
          (preimage_mono hg.2.2.1))
  · change Integrable (fun x => (pullCutoff g x / Real.sqrt m)^2) euclideanLaw
    simpa only [div_pow, Real.sq_sqrt hm.le] using hpull.div_const m
  · change (∫ x, (pullCutoff g x / Real.sqrt m)^2 ∂euclideanLaw) = 1
    simp_rw [div_pow, Real.sq_sqrt hm.le]
    rw [integral_div, hmass, div_self hm.ne']
  · intro x
    change (pullCutoff g x / Real.sqrt m)^2 ≤ m⁻¹
    rw [div_pow, Real.sq_sqrt hm.le]
    exact (div_le_iff₀ hm).mpr (by
      rw [inv_mul_cancel₀ hm.ne']
      exact pow_le_one₀ (hg.2.2.2.1 _).1 (hg.2.2.2.1 _).2)
  · change Integrable (orbitalGradient (cutoffOrbital g m)) euclideanLaw
    rw [show orbitalGradient (cutoffOrbital g m) =
      (fun x => ‖fderiv ℝ g (pointEquiv x)‖^2/m) from funext (cutoffOrbital_gradient g hd m hm)]
    exact hgrad.div_const m
  · change (∫ x, orbitalGradient (cutoffOrbital g m) x ∂euclideanLaw) ≤ cutoffEnergy g
    simp_rw [cutoffOrbital_gradient g hd m hm]
    rw [integral_div, hgradmass]
    rfl

theorem VolumeOrbitalStatement_holds : CFD.VolumeOrbitalStatement := by
  intro q hq
  obtain ⟨g, hg, he⟩ := SUPC.shapeScale_orbital q hq
  obtain ⟨hv, hb⟩ := cutoffOrbital_valid q hq g hg
  exact ⟨cutoffOrbital g _, hv, hb, he⟩

end SFLean.Full.W.CFD
