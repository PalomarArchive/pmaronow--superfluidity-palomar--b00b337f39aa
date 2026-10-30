module

public import SFLean.W.DEDUP04.MassDerivative

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.DEDUP04
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.DEDUP04
open SFLean.Full.W.THW036

theorem normalized_derivative_formula {j : ℕ} (g : Geometry) (r : ℝ)
    (w : Orbital) (hw : orbitalValid g w) (X : Config j) (y : Point)
    {D : Config j →L[ℝ] ℝ} (hD : HasFDerivAt (fiberMass g r w) D X)
    (hm : 3/4 ≤ fiberMass g r w X)
    (hd : DifferentiableAt ℝ (rawInsertion g r w j) (Fin.cons y X)) :
    DifferentiableAt ℝ
      (fun Y : Config (j+1) => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ))
      (Fin.cons y X) ∧
    ∀ p : Direction (j+1),
      derivative (j+1)
        (fun Y => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ)) p (Fin.cons y X) =
      (((rawCoordinate g r w j p (Fin.cons y X) -
        (D (tailProjection j (Pi.single p.1 (Pi.single p.2 1))) /
          (2 * fiberMass g r w X)) * rawOrbital g r w X y) /
          Real.sqrt (fiberMass g r w X) : ℝ) : ℂ) := by
  have hmpos : 0 < fiberMass g r w X := by linarith
  have hspos : 0 < Real.sqrt (fiberMass g r w X) := Real.sqrt_pos.2 hmpos
  have hs : (1/2 : ℝ) < Real.sqrt (fiberMass g r w X) := by
    nlinarith [Real.sq_sqrt hmpos.le]
  have htail : HasFDerivAt (fun Y : Config (j+1) => fiberMass g r w (Fin.tail Y))
      (D.comp (tailProjection j)) (Fin.cons y X) := by
    simpa only [Function.comp_def, tailProjection_apply, Fin.tail_cons] using
      hD.comp (Fin.cons y X) (tailProjection j).hasFDerivAt
  have hsqrt := htail.sqrt (by simpa only [Fin.tail_cons] using hmpos.ne')
  have hinv := (hasDerivAt_inv (x := Real.sqrt (fiberMass g r w X)) hspos.ne').comp_hasFDerivAt
    (f := fun Y : Config (j+1) => Real.sqrt (fiberMass g r w (Fin.tail Y)))
    (Fin.cons y X) hsqrt
  have hprod := hd.hasFDerivAt.mul hinv
  have heq : (fun Y : Config (j+1) => normalizedOrbital g r w (Fin.tail Y) (Y 0)) =ᶠ[
      nhds (Fin.cons y X)] fun Y => rawInsertion g r w j Y *
        (Real.sqrt (fiberMass g r w (Fin.tail Y)))⁻¹ := by
    have hc : Continuous (fun Y : Config (j+1) => Real.sqrt (fiberMass g r w (Fin.tail Y))) :=
      Real.continuous_sqrt.comp ((continuous_fiberMass g r w hw).comp (tailProjection j).continuous)
    have hopen : IsOpen {Y : Config (j+1) |
        (1/2 : ℝ) < Real.sqrt (fiberMass g r w (Fin.tail Y))} :=
      isOpen_lt continuous_const hc
    have hmem : Fin.cons y X ∈ {Y : Config (j+1) |
        (1/2 : ℝ) < Real.sqrt (fiberMass g r w (Fin.tail Y))} := by
      simp only [Set.mem_ofPred_eq, Fin.tail_cons]
      exact hs
    have hnear := hopen.mem_nhds hmem
    filter_upwards [hnear] with Y hY
    unfold normalizedOrbital
    rw [max_eq_left hY.le]
    rfl
  have hreal := hprod.congr_of_eventuallyEq heq
  have hcomplex := Complex.ofRealCLM.hasFDerivAt.comp
    (f := fun Y : Config (j+1) => normalizedOrbital g r w (Fin.tail Y) (Y 0))
    (Fin.cons y X) hreal
  refine ⟨hcomplex.differentiableAt, ?_⟩
  intro p
  have hder := hcomplex.fderiv
  simp only [Function.comp_def, Complex.ofRealCLM_apply] at hder
  rw [derivative, hder]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    add_apply, smul_apply, smul_eq_mul,
    rawInsertion, Fin.tail_cons, Fin.cons_zero, Real.sq_sqrt hmpos.le]
  apply congrArg (fun a : ℝ => (a : ℂ))
  change rawOrbital g r w X y *
      (-(fiberMass g r w X)⁻¹ * ((1/(2*Real.sqrt (fiberMass g r w X))) *
        D (tailProjection j (Pi.single p.1 (Pi.single p.2 1))))) +
      (Real.sqrt (fiberMass g r w X))⁻¹ * rawCoordinate g r w j p (Fin.cons y X) = _
  field_simp; ring

theorem normalized_coordinate_estimate {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (w : Orbital) (hw : orbitalValid g w) (X : Config j)
    (hm : 3/4 ≤ fiberMass g r w X)
    (hd : ∀ᵐ y ∂pointLaw g,
      DifferentiableAt ℝ (rawInsertion g r w j) (Fin.cons y X))
    (hi : ∀ p : Direction (j+1), Integrable (fun y =>
      rawCoordinate g r w j p (Fin.cons y X)^2) (pointLaw g)) :
    (∀ᵐ y ∂pointLaw g, DifferentiableAt ℝ
      (fun Y : Config (j+1) => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ))
      (Fin.cons y X)) ∧
    ∀ p : Direction (j+1),
      Integrable (fun y => ‖derivative (j+1)
        (fun Y => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ)) p
        (Fin.cons y X)‖^2) (pointLaw g) ∧
      (∫ y, ‖derivative (j+1)
        (fun Y => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ)) p
        (Fin.cons y X)‖^2 ∂pointLaw g) ≤
        (∫ y, rawCoordinate g r w j p (Fin.cons y X)^2 ∂pointLaw g) / fiberMass g r w X := by
  obtain ⟨D, hD, hDcoord⟩ := fiberMass_hasFDerivAt g hr w hw X hd
  have hformula := hd.mono (fun y hy => normalized_derivative_formula g r w hw X y hD hm hy)
  refine ⟨hformula.mono (fun _ h => h.1), ?_⟩
  have hmpos : 0 < fiberMass g r w X := by linarith
  have hf2 := rawOrbital_sq_integrable g r w hw X
  intro p
  have hfd : Integrable (fun y => rawOrbital g r w X y *
      rawCoordinate g r w j p (Fin.cons y X)) (pointLaw g) := by
    apply integrable_product_of_squares _ _ hf2 (hi p)
    · exact ((continuous_rawOrbital g r w hw.1.continuous).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact ((measurable_fderiv_apply_const ℝ (rawInsertion g r w j)
        (Pi.single p.1 (Pi.single p.2 1))).comp (by fun_prop)).aestronglyMeasurable
  rcases p with ⟨i,c⟩
  cases i using Fin.cases with
  | zero =>
    have he : (fun y => ‖derivative (j+1)
        (fun Y => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ)) (0,c)
        (Fin.cons y X)‖^2) =ᵐ[pointLaw g]
        fun y => (rawCoordinate g r w j (0,c) (Fin.cons y X) /
          Real.sqrt (fiberMass g r w X))^2 := by
      filter_upwards [hformula] with y hy
      rw [hy.2]
      simp only [tailProjection_head_coordinate, map_zero, zero_div, zero_mul, sub_zero,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    constructor
    · apply Integrable.congr _ he.symm
      simpa only [div_pow] using (hi (0,c)).div_const ((Real.sqrt (fiberMass g r w X))^2)
    · rw [integral_congr_ae he]
      simp_rw [div_pow]
      rw [integral_div, Real.sq_sqrt hmpos.le]
  | succ i =>
    let b : ℝ := (∫ y, rawOrbital g r w X y *
      rawCoordinate g r w j (i.succ,c) (Fin.cons y X) ∂pointLaw g) / fiberMass g r w X
    have he : (fun y => ‖derivative (j+1)
        (fun Y => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ)) (i.succ,c)
        (Fin.cons y X)‖^2) =ᵐ[pointLaw g]
        fun y => ((rawCoordinate g r w j (i.succ,c) (Fin.cons y X) - b *
          rawOrbital g r w X y) / Real.sqrt (fiberMass g r w X))^2 := by
      filter_upwards [hformula] with y hy
      rw [hy.2, tailProjection_old_coordinate (i,c), hDcoord (i,c)]
      have hc : (2*(∫ z, rawOrbital g r w X z *
          rawCoordinate g r w j (i.succ,c) (Fin.cons z X) ∂pointLaw g)) /
          (2*fiberMass g r w X) = b := by dsimp [b]; ring
      rw [hc]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact ⟨(normalized_projection_integrable hf2 (hi (i.succ,c)) hfd b _
        (Real.sqrt_pos.2 hmpos)).congr he.symm,
      (integral_congr_ae he).le.trans (normalized_projection_contraction hf2 (hi (i.succ,c))
        hfd hmpos rfl)⟩

end SFLean.Full.W.DEDUP04
