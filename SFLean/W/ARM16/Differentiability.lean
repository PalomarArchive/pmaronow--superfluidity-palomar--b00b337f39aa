module

public import SFLean.W.ARM16.Regularity

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.ARM16

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW036

def ambientLaw (j : ℕ) : Measure (Config j) := Measure.pi (fun _ => euclideanLaw)

theorem torus_config_le (L : OAI.HardSphere.Length) (j : ℕ) :
    configLaw (.torus L) j ≤ ambientLaw j := by
  let : SigmaFinite realLaw := by unfold realLaw; infer_instance
  let : SigmaFinite euclideanLaw := by unfold euclideanLaw; infer_instance
  have hp : pointLaw (.torus L) =
      euclideanLaw.restrict (univ.pi (fun _ : Fin 3 => Ico 0 L.val)) := by
    exact (Measure.restrict_pi_pi (fun _ : Fin 3 => realLaw) _).symm
  unfold configLaw ambientLaw
  rw [hp, ← Measure.restrict_pi_pi]
  exact Measure.restrict_le_self

theorem ae_differentiable {j : ℕ} {f : Config j → ℝ} {K : ℝ≥0}
    (L : OAI.HardSphere.Length) (hf : LipschitzWith K f) :
    ∀ᵐ X ∂configLaw (.torus L) j, DifferentiableAt ℝ f X := by
  let : (ambientLaw j).IsAddHaarMeasure := by
    unfold ambientLaw euclideanLaw realLaw
    infer_instance
  exact (hf.ae_differentiableAt (μ := ambientLaw j)).filter_mono
    (ae_mono (torus_config_le L j))

theorem torus_point_finite (L : OAI.HardSphere.Length) :
    IsFiniteMeasure (pointLaw (.torus L)) :=
  ⟨by rw [SFLean.Full.W.THW051.torus_pointLaw_univ]; exact ENNReal.ofReal_lt_top⟩

theorem ae_cons {j : ℕ} (L : OAI.HardSphere.Length) {P : Config (j+1) → Prop}
    (h : ∀ᵐ Y ∂configLaw (.torus L) (j+1), P Y) :
    ∀ᵐ X ∂configLaw (.torus L) j, ∀ᵐ y ∂pointLaw (.torus L), P (Fin.cons y X) := by
  let := torus_point_finite L
  let : IsFiniteMeasure (configLaw (.torus L) j) := by unfold configLaw; infer_instance
  have hm := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (j+1) => pointLaw (.torus L)) 0).symm
  have hs := hm.comp (Measure.measurePreserving_swap
    (μ := configLaw (.torus L) j) (ν := pointLaw (.torus L)))
  have hp : MeasurePreserving (fun p : Config j × Point => (Fin.cons p.2 p.1 : Config (j+1)))
      ((configLaw (.torus L) j).prod (pointLaw (.torus L)))
      (configLaw (.torus L) (j+1)) := by
    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero', Function.comp_def, configLaw] using! hs
  exact Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae h)

theorem normalized_ae_differentiable {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.torus L) w) :
    ∀ᵐ X ∂configLaw (.torus L) j, ∀ᵐ y ∂pointLaw (.torus L),
      DifferentiableAt ℝ (fun Y : Config (j+1) =>
        (normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ)) (Fin.cons y X) := by
  obtain ⟨K, hK⟩ := cutoffRatio_lipschitz (j := j) L hr w hw
  apply ae_cons L
  filter_upwards [ae_differentiable L hK] with Y hY
  have hh : DifferentiableAt ℝ (fun Z : Config (j+1) => w.value (Z 0)) Y :=
    (hw.1.differentiable (by simp)).differentiableAt.comp Y (differentiableAt_apply 0 Y)
  have he : (fun Z : Config (j+1) =>
      (normalizedOrbital (.torus L) r w (Fin.tail Z) (Z 0) : ℂ)) =
      (fun Z => ((w.value (Z 0)*cutoffRatio L r w Z : ℝ) : ℂ)) := by
    funext Z
    rw [normalizedOrbital_eq_ratio]
  rw [he]
  exact Complex.ofRealCLM.differentiableAt.comp Y (hh.mul hY)

theorem ofReal_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun z => (f z : ℂ)) x v = (fderiv ℝ f x v : ℂ) := by
  exact congrArg (fun D : E →L[ℝ] ℂ => D v)
    (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

theorem head_gradient_bound {j : ℕ} (g : Geometry) (w : Orbital)
    (hw : orbitalValid g w) (Y : Config (j+1)) (p : Direction (j+1)) :
    ‖fderiv ℝ (fun Z : Config (j+1) => w.value (Z 0)) Y
      (Pi.single p.1 (Pi.single p.2 1))‖^2 ≤ orbitalGradient w (Y 0) := by
  have hd := ((hw.1.differentiable (by simp)).differentiableAt.hasFDerivAt.comp Y
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j+1) => Point) 0).hasFDerivAt).fderiv
  change fderiv ℝ (fun Z : Config (j+1) => w.value (Z 0)) Y =
    fderiv ℝ w.value (Y 0) ∘L (ContinuousLinearMap.proj 0) at hd
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  by_cases hp : p.1 = 0
  · simp only [Pi.single_apply, hp, ite_true]
    exact Finset.single_le_sum
      (f := fun c : Fin 3 => ‖fderiv ℝ w.value (Y 0) (Pi.single c 1)‖^2)
      (fun c _ => sq_nonneg _) (Finset.mem_univ p.2)
  · simp only [Pi.single_apply, Ne.symm hp, ite_false, map_zero, norm_zero, zero_pow
      (by decide : 2 ≠ 0)]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem normalized_derivative_bound {j : ℕ} (L : OAI.HardSphere.Length)
    (r : ℝ) (w : Orbital) (hw : orbitalValid (.torus L) w) {K : ℝ≥0}
    (hK : LipschitzWith K (cutoffRatio (j := j) L r w))
    (Y : Config (j+1)) (hY : DifferentiableAt ℝ (cutoffRatio L r w) Y)
    (p : Direction (j+1)) :
    ‖derivative (j+1) (fun Z =>
      (normalizedOrbital (.torus L) r w (Fin.tail Z) (Z 0) : ℂ)) p Y‖^2 ≤
        8*orbitalGradient w (Y 0)+2*(K : ℝ)^2*w.value (Y 0)^2 := by
  let e : Config (j+1) := Pi.single p.1 (Pi.single p.2 1)
  let d := fderiv ℝ (cutoffRatio L r w) Y e
  let b := fderiv ℝ (fun Z : Config (j+1) => w.value (Z 0)) Y e
  have hh : DifferentiableAt ℝ (fun Z : Config (j+1) => w.value (Z 0)) Y :=
    (hw.1.differentiable (by simp)).differentiableAt.comp Y (differentiableAt_apply 0 Y)
  have he : ‖e‖ = 1 := by simp [e, Pi.norm_single]
  have hd : |d| ≤ (K : ℝ) := by
    calc
      |d| ≤ ‖fderiv ℝ (cutoffRatio L r w) Y‖*‖e‖ :=
        by simpa only [d, Real.norm_eq_abs] using
          (fderiv ℝ (cutoffRatio L r w) Y).le_opNorm e
      _ ≤ (K : ℝ)*1 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hK)
        he.le (norm_nonneg _) K.coe_nonneg
      _ = _ := mul_one _
  have hd2 : d^2 ≤ (K : ℝ)^2 := by
    nlinarith [mul_self_le_mul_self (abs_nonneg d) hd, sq_abs d]
  have hq2 : cutoffRatio L r w Y ^2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (abs_nonneg (cutoffRatio L r w Y))
      (cutoffRatio_abs_le L r w Y), sq_abs (cutoffRatio L r w Y)]
  have hb : b^2 ≤ orbitalGradient w (Y 0) := by
    simpa only [Real.norm_eq_abs, sq_abs] using head_gradient_bound (.torus L) w hw Y p
  have hid : derivative (j+1) (fun Z =>
      (normalizedOrbital (.torus L) r w (Fin.tail Z) (Z 0) : ℂ)) p Y =
        ((w.value (Y 0)*d+cutoffRatio L r w Y*b : ℝ) : ℂ) := by
    simp_rw [normalizedOrbital_eq_ratio]
    unfold derivative
    have hm : DifferentiableAt ℝ (fun Z : Config (j+1) =>
        w.value (Z 0)*cutoffRatio L r w Z) Y := hh.mul hY
    rw [ofReal_fderiv hm, fderiv_fun_mul hh hY]
    rfl
  rw [hid, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 := mul_le_mul_of_nonneg_left hd2 (sq_nonneg (w.value (Y 0)))
  have h2 := mul_le_mul_of_nonneg_right hq2 (sq_nonneg b)
  nlinarith [sq_nonneg (w.value (Y 0)*d-cutoffRatio L r w Y*b)]

theorem normalized_derivatives_integrable {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.torus L) w) :
    ∀ᵐ X ∂configLaw (.torus L) j, ∀ p : Direction (j+1), Integrable (fun y =>
      ‖derivative (j+1) (fun Y =>
        (normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ))
        p (Fin.cons y X)‖^2) (pointLaw (.torus L)) := by
  obtain ⟨K, hK⟩ := cutoffRatio_lipschitz (j := j) L hr w hw
  filter_upwards [ae_cons L (ae_differentiable L hK)] with X hX
  intro p
  have hm : Measurable (fun y => derivative (j+1) (fun Y =>
      (normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ)) p (Fin.cons y X)) := by
    exact (((ContinuousLinearMap.apply ℝ ℂ
      (Pi.single p.1 (Pi.single p.2 1) : Config (j+1))).continuous.measurable).comp
      (measurable_fderiv ℝ _)).comp
      (continuous_id.finCons continuous_const).measurable
  apply ((hw.2.2.2.2.2.2.1.const_mul 8).add
    (hw.2.2.1.const_mul (2*(K : ℝ)^2))).mono' (hm.norm.pow_const 2).aestronglyMeasurable
  filter_upwards [hX] with y hy
  simpa only [Fin.cons_zero, Real.norm_eq_abs, abs_pow, abs_norm, Pi.add_apply] using
    normalized_derivative_bound L r w hw hK (Fin.cons y X) hy p

end SFLean.Full.W.ARM16
