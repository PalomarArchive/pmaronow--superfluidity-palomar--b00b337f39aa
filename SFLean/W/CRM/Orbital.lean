module

public import SFLean.Full.Contrib.CRM.Insertion
public import SFLean.W.CRM.Geometry
public import SFLean.W.THW038.Profile
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace SFLean.Full.W.CRM
open SFLean.Full.Contrib.CRM SFLean.Full.Thermal.Energy

theorem bulk_gradient (g : SFLean.Full.Defs.Paths.R3 → ℝ) (hg : Differentiable ℝ g)
    (x : Point) : SFLean.Full.W.THW038.gradientSquare (bulkProfile g) x =
      ‖fderiv ℝ g (WithLp.toLp 2 x)‖^2 := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hd : fderiv ℝ (bulkProfile g) x = (fderiv ℝ g (e x)).comp e.toContinuousLinearMap :=
    ((hg (e x)).hasFDerivAt.comp x e.hasFDerivAt).fderiv
  rw [(EuclideanSpace.basisFun (Fin 3) ℝ).norm_dual]
  simp only [SFLean.Full.W.THW038.gradientSquare, hd,
    ContinuousLinearMap.comp_apply, Real.norm_eq_abs, sq_abs]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  exact (EuclideanSpace.basisFun_apply (Fin 3) ℝ i).symm

theorem BulkOrbitalStatement_holds : SFLean.Full.Contrib.CRM.BulkOrbitalStatement := by
  intro U ho hb hn g hg he
  let : Measure.IsAddHaarMeasure SFLean.Full.Defs.Paths.euclideanLebesgue := by
    unfold SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  let f := bulkProfile g
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hf : ContDiff ℝ ∞ f := hg.1.comp e.contDiff
  have hc : HasCompactSupport f := hg.2.1.comp_homeomorph e.toHomeomorph
  have hs : tsupport f ⊆ coordinates U :=
    (tsupport_comp_subset_preimage g e.continuous).trans
      (preimage_mono hg.2.2.1)
  have hm : SFLean.Full.W.THW038.profileMass f =
      ∫ x, g x^2 ∂SFLean.Full.Defs.Paths.euclideanLebesgue := by
    change (∫ x, g (WithLp.toLp 2 x)^2 ∂euclideanLaw) = _
    exact point_preserving.integral_comp (MeasurableEquiv.toLp 2 Point).measurableEmbedding
      (fun x => g x^2)
  have hgrad : SFLean.Full.W.THW038.profileEnergy f =
      ∫ x, ‖fderiv ℝ g x‖^2 ∂SFLean.Full.Defs.Paths.euclideanLebesgue := by
    change (∫ x, SFLean.Full.W.THW038.gradientSquare (bulkProfile g) x ∂euclideanLaw) = _
    simp_rw [bulk_gradient g (hg.1.differentiable (by simp))]
    exact point_preserving.integral_comp (MeasurableEquiv.toLp 2 Point).measurableEmbedding
      (fun x : SFLean.Full.Defs.Paths.R3 => ‖fderiv ℝ g x‖^2)
  have hmass : 0 < SFLean.Full.W.THW038.profileMass f := hm ▸ hg.2.2.2.2.2.2.1
  have hv : 0 < size (.container (coordinates U)) := by
    change 0 < (euclideanLaw (coordinates U)).toReal
    rw [volume_coordinates U ho.measurableSet]
    exact ENNReal.toReal_pos (ho.measure_pos _ hn).ne' hb.measure_lt_top.ne
  refine ⟨SFLean.Full.W.THW038.profileOrbital f,
    SFLean.Full.W.THW038.profileOrbital_valid hf hc hs
      (fun x => hg.2.2.2.1 _) hmass, ?_, ?_⟩
  · change (SFLean.Full.W.THW038.profileMass f)⁻¹ ≤ 2/size (.container (coordinates U))
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hmass hv).2
    rw [hm]
    have hsize : size (.container (coordinates U)) =
        SFLean.Full.Challenge.V2.Stiffness.shapeVolume U := by
      exact congrArg ENNReal.toReal (volume_coordinates U ho.measurableSet)
    rw [hsize, one_mul]
    have hhalf : SFLean.Full.Challenge.V2.Stiffness.shapeVolume U/2 ≤
        ∫ x, g x^2 ∂SFLean.Full.Defs.Paths.euclideanLebesgue := hg.2.2.2.2.2.2.2
    linarith
  · change (SFLean.Full.W.THW038.profileMass f)⁻¹ *
      SFLean.Full.W.THW038.profileEnergy f ≤ 1
    rw [hm, hgrad]
    change (∫ x, ‖fderiv ℝ g x‖^2 ∂SFLean.Full.Defs.Paths.euclideanLebesgue) /
      (∫ x, g x^2 ∂SFLean.Full.Defs.Paths.euclideanLebesgue) ≤ 1 at he
    simpa only [div_eq_mul_inv,
      mul_comm] using he

end SFLean.Full.W.CRM
