module

public import SFLean.W.CRM20.Product

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.CRM20
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.ARM1801
open SFLean.Full.W.DEDUP05

theorem orbital_memLp {g : Geometry} {w : Orbital} (hw : orbitalValid g w) :
    MemLp (fun y => (w.value y : ℂ)) 2 (pointLaw g) := by
  apply (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp hw.1.continuous).aestronglyMeasurable).mpr
  simpa only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hw.2.2.1

theorem container_orbital_derivative_memLp {U : Set Point} {w : Orbital}
    (hw : orbitalValid (.container U) w) (c : Fin 3) :
    MemLp (fun y => fderiv ℝ (fun y => (w.value y : ℂ)) y (Pi.single c 1)) 2
      (pointLaw (.container U)) := by
  have : IsLocallyFiniteMeasure (pointLaw (.container U)) := by
    unfold pointLaw euclideanLaw realLaw
    infer_instance
  have hW : ContDiff ℝ ∞ (fun y => (w.value y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hw.1
  exact ((hW.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hw.2.1.1.comp_left (g := Complex.ofReal) rfl).fderiv_apply ℝ (Pi.single c 1))

theorem container_gradient_rule {U : Set Point} {r : ℝ} {w : Orbital} {j : ℕ}
    {u : Jet (.container U) j} {v : Jet (.container U) (j+1)}
    (hw : orbitalValid (.container U) w)
    (hu : u ∈ formDomain (.container U) r j univ false)
    (hv : v ∈ formDomain (.container U) r (j+1) univ false)
    (hrel : insertionRelation r w u v) :
    ∀ᵐ Y ∂configLaw (.container U) (j+1),
      (∀ c : Fin 3, v.2 (0,c) Y = u.1 (Fin.tail Y) *
        derivative (j+1) (insertionMultiplier (.container U) r w) (0,c) Y) ∧
      (∀ q : Direction j, v.2 (q.1.succ,q.2) Y =
        insertionMultiplier (.container U) r w Y * u.2 q (Fin.tail Y) +
          u.1 (Fin.tail Y) * derivative (j+1)
            (insertionMultiplier (.container U) r w) (q.1.succ,q.2) Y) := by
  have hhaar : (configLaw (.container U) (j+1)).IsAddHaarMeasure := by
    unfold configLaw pointLaw euclideanLaw realLaw
    infer_instance
  let := hhaar
  let W : Point → ℂ := fun y => (w.value y : ℂ)
  have hW : ContDiff ℝ ∞ W := Complex.ofRealCLM.contDiff.comp hw.1
  have hWc : HasCompactSupport W := hw.2.1.1.comp_left (g := Complex.ofReal) rfl
  let hWm := orbital_memLp hw
  let hWd := container_orbital_derivative_memLp hw
  let b : Config (j+1) → ℂ := fun Y => (containerRatio U r w Y : ℂ)
  obtain ⟨K, hKr⟩ := containerRatio_lipschitz U r w hw j
  have hb : LipschitzWith (1*K) b := Complex.isometry_ofReal.lipschitzWith.comp hKr
  have hB (Y) : ‖b Y‖ ≤ (2 : ℝ≥0) := by
    simpa only [b, Complex.norm_real, Real.norm_eq_abs, NNReal.coe_ofNat] using
      containerRatio_bound U r w Y
  have hbm : MemLp b ∞ (configLaw (.container U) (j+1)) :=
    memLp_top_of_bound hb.continuous.aestronglyMeasurable 2 (Eventually.of_forall hB)
  have hbd (p : Direction (j+1)) :
      MemLp (derivative (j+1) b p) ∞ (configLaw (.container U) (j+1)) := by
    apply memLp_top_of_bound
      (measurable_fderiv_apply_const ℝ b (Pi.single p.1 (Pi.single p.2 1))).aestronglyMeasurable K
    apply Eventually.of_forall
    intro Y
    exact ((fderiv ℝ b Y).le_opNorm _).trans (by
      simpa only [Pi.norm_single, norm_one, mul_one, NNReal.coe_mul, NNReal.coe_one,
        one_mul] using norm_fderiv_le_of_lipschitz ℝ hb)
  let P := prependJet (n := j) (hWm.toLp W) (fun c => (hWd c).toLp _)
  let A : Jet (.container U) j →L[ℂ] Jet (.container U) (j+1) :=
    (multiplyJet b hbm hbd).comp P
  have hAcore : ∀ z ∈ smoothCore (.container U) r j univ false,
      ∀ (p : Direction (j+1)) (φ : Config (j+1) → ℝ), ContDiff ℝ ∞ φ →
        HasCompactSupport φ →
        (∫ Y, φ Y • (A z).2 p Y ∂configLaw (.container U) (j+1)) =
          -(∫ Y, fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) •
            (A z).1 Y ∂configLaw (.container U) (j+1)) := by
    rintro z ⟨f, hf, _, hfc, _, _, hfm, hfd, rfl⟩ p φ hφ hc
    dsimp only [A, ContinuousLinearMap.comp_apply, P]
    rw [prependJet_function hf hW hfm hWm hfd hWd]
    exact multiply_smooth_ibp hb hB (tensorFunction_smooth hf hW)
      (tensorFunction_compact f W hfc hWc) hbm hbd (tensorFunction_memLp hfm hWm)
      (tensorFunction_derivative_memLp hf hW hfm hWm hfd hWd) p φ hφ hc
  have hPs : (P u).1 =ᵐ[configLaw (.container U) (j+1)]
      (fun Y => u.1 (Fin.tail Y) * W (Y 0)) :=
    headTensor_toLp_coe (.container U) j hWm u.1
  have hAs : (A u).1 =ᵐ[configLaw (.container U) (j+1)]
      (fun Y => b Y * (u.1 (Fin.tail Y) * W (Y 0))) :=
    (multiplyJet_scalar_ae b hbm hbd (P u)).trans
      (hPs.mono fun Y hY => congrArg (b Y * ·) hY)
  have hs : v.1 = (A u).1 := by
    apply Lp.ext
    filter_upwards [hrel, hAs] with Y hY hAY
    rw [hY, hAY]
    simp only [normalized_container_factor, Complex.ofReal_mul]
    dsimp only [W, b]
    ring
  have hvg : ∀ (p : Direction (j+1)) (φ : Config (j+1) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ Y, φ Y • v.2 p Y ∂configLaw (.container U) (j+1)) =
          -(∫ Y, fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) • v.1 Y
            ∂configLaw (.container U) (j+1)) := by
    intro p φ hφ hc
    exact SFLean.Full.W.THW021.form_ibp (.container U) (j+1)
      (configLaw (.container U) (j+1)) univ (by simp) r univ false v hv p φ hφ hc
      (subset_univ _)
  have he : v.2 = (A u).2 := gradient_eq_of_ibp hs hvg (map_ibp A hAcore hu)
  have hPnew (c : Fin 3) : (P u).2 (0,c) =ᵐ[configLaw (.container U) (j+1)]
      (fun Y => u.1 (Fin.tail Y) * fderiv ℝ W (Y 0) (Pi.single c 1)) :=
    headTensor_toLp_coe (.container U) j (hWd c) u.1
  have hPold (q : Direction j) : (P u).2 (q.1.succ,q.2) =ᵐ[configLaw (.container U) (j+1)]
      (fun Y => u.2 q (Fin.tail Y) * W (Y 0)) :=
    headTensor_toLp_coe (.container U) j hWm (u.2 q)
  have hPhi : insertionMultiplier (j := j) (.container U) r w =
      fun Y => W (Y 0) * b Y := by
    funext Y
    simp [insertionMultiplier, normalized_container_factor, W, b]
  have hDhead (Y : Config (j+1)) (p : Direction (j+1)) :
      derivative (j+1) (fun Y => W (Y 0)) p Y =
        Fin.cases (fderiv ℝ W (Y 0) (Pi.single p.2 1)) (fun _ => 0) p.1 := by
    have htf : tensorFunction (fun _ : Config j => (1 : ℂ)) W =
        fun Z : Config (j+1) => W (Z 0) := by
      funext Z
      exact one_mul _
    have ht := tensorFunction_derivative (contDiff_const (c := (1 : ℂ))) hW Y p
    rw [htf] at ht
    simpa [derivative] using ht
  have hD (Y : Config (j+1)) (hY : DifferentiableAt ℝ b Y) (p : Direction (j+1)) :
      derivative (j+1) (insertionMultiplier (.container U) r w) p Y =
        (Fin.cases (fderiv ℝ W (Y 0) (Pi.single p.2 1)) (fun _ => 0) p.1) * b Y +
          W (Y 0) * derivative (j+1) b p Y := by
    rw [hPhi]
    have hdhead : DifferentiableAt ℝ (fun Y : Config (j+1) => W (Y 0)) Y :=
      (hW.comp (contDiff_apply ℝ Point (0 : Fin (j+1)))).differentiable (by simp) Y
    change fderiv ℝ (fun Y => W (Y 0) * b Y) Y _ = _
    rw [fderiv_fun_mul hdhead hY]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change W (Y 0) * derivative (j+1) b p Y +
      b Y * derivative (j+1) (fun Y => W (Y 0)) p Y = _
    rw [hDhead]
    ring
  filter_upwards [hPs, ae_all_iff.mpr hPnew, ae_all_iff.mpr hPold,
    ae_all_iff.mpr (multiplyJet_gradient_ae b hbm hbd (P u)),
    hb.ae_differentiableAt (μ := configLaw (.container U) (j+1))]
    with Y hPsY hPnY hPoY hAY hbY
  constructor
  · intro c
    rw [he]
    change (multiplyJet b hbm hbd (P u)).2 (0,c) Y = _
    rw [hAY (0,c), hPnY c, hPsY, hD Y hbY (0,c), Fin.cases_zero]
    ring
  · intro q
    rw [he]
    change (multiplyJet b hbm hbd (P u)).2 (q.1.succ,q.2) Y = _
    rw [hAY (q.1.succ,q.2), hPoY q, hPsY, hD Y hbY (q.1.succ,q.2),
      Fin.cases_succ, hPhi]
    ring

end SFLean.Full.W.CRM20
