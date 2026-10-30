module

public import SFLean.W.HFKA04.L2

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA04

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def l2Multiple (c : ℂ) (hc : c ≠ 0) : EuclideanL2 ι ≃L[ℂ] EuclideanL2 ι where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℂ (EuclideanL2 ι) c hc
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

def jetCoefficient (κ : ι → ℝ) (p : Option ι) : ℂ :=
  p.elim 1 (fun i => (Real.sqrt (κ i) : ℂ))

omit [Fintype ι] [DecidableEq ι] in
theorem jetCoefficient_ne_zero {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (p : Option ι) :
    jetCoefficient κ p ≠ 0 := by
  cases p with
  | none => exact one_ne_zero
  | some i =>
    change (Real.sqrt (κ i) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.2 (hκ i)).ne'

def scaleJet (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) :
    Operators.FormJet (EuclideanL2 ι) ι ≃L[ℂ] Operators.FormJet (EuclideanL2 ι) ι :=
  (PiLp.continuousLinearEquiv 2 ℂ _).trans
    ((ContinuousLinearEquiv.piCongrRight (fun p : Option ι =>
      (scaleUnitary κ hκ).toContinuousLinearEquiv.trans
        (l2Multiple (jetCoefficient κ p) (jetCoefficient_ne_zero hκ p)))).trans
      (PiLp.continuousLinearEquiv 2 ℂ _).symm)

theorem scaleJet_apply (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (u : Operators.FormJet (EuclideanL2 ι) ι) (p : Option ι) :
    (scaleJet κ hκ u).ofLp p = jetCoefficient κ p • scaleUnitary κ hκ (u.ofLp p) := rfl

@[simp] theorem scaleJet_scalar (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (u : Operators.FormJet (EuclideanL2 ι) ι) :
    Operators.scalar (scaleJet κ hκ u) = scaleUnitary κ hκ (Operators.scalar u) := by
  change (1 : ℂ) • scaleUnitary κ hκ (Operators.scalar u) = _
  exact one_smul _ _

@[simp] theorem scaleJet_gradient (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (u : Operators.FormJet (EuclideanL2 ι) ι) (i : ι) :
    Operators.gradient (scaleJet κ hκ u) i =
      (Real.sqrt (κ i) : ℂ) • scaleUnitary κ hκ (Operators.gradient u i) := rfl

theorem scaleDerivative (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    {f : Euclidean ι → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) (i : ι) :
    euclideanDerivative ι (fun x => c * f (diagonalScale κ x)) i =
      fun x => (Real.sqrt (κ i) : ℂ) * (c * euclideanDerivative ι f i (diagonalScale κ x)) := by
  funext x
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  change fderiv ℝ (c • (f ∘ scaleEquiv κ hκ)) x
    (EuclideanSpace.basisFun ι ℝ i) = _
  rw [fderiv_const_smul ((hd.comp (scaleEquiv κ hκ).differentiable) x),
    fderiv_comp x (hd _) (scaleEquiv κ hκ).differentiableAt]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.fderiv]
  change c * fderiv ℝ f (diagonalScale κ x)
    (scaleEquiv κ hκ (EuclideanSpace.basisFun ι ℝ i)) = _
  rw [scaleEquiv_basis, map_smul]
  change c * (Real.sqrt (κ i) • euclideanDerivative ι f i (diagonalScale κ x)) = _
  simp [Algebra.smul_def, mul_left_comm]

theorem scale_smoothJet (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) {u : Operators.FormJet (EuclideanL2 ι) ι}
    (hu : u ∈ euclideanSmoothJets ι G) :
    scaleJet κ hκ u ∈ euclideanSmoothJets ι (scaledDomain κ G) := by
  rcases hu with ⟨f, hf, hc, hs, h₀, hg, rfl⟩
  let c : ℂ := (Real.sqrt (scaleJacobian κ) : ℂ)
  let f' : Euclidean ι → ℂ := fun x => c * f (diagonalScale κ x)
  have h₀' : MemLp f' 2 (euclideanLaw ι) := (scale_memLp hκ h₀).const_smul c
  have hg' : ∀ i, MemLp (euclideanDerivative ι f' i) 2 (euclideanLaw ι) := by
    intro i
    rw [scaleDerivative κ hκ hf c i]
    exact ((scale_memLp hκ (hg i)).const_smul c).const_smul (Real.sqrt (κ i) : ℂ)
  refine ⟨f', hf.comp (scaleEquiv κ hκ).contDiff |>.const_smul c, ?_, ?_, h₀', hg', ?_⟩
  · exact (hc.comp_homeomorph (scaleEquiv κ hκ).toHomeomorph).smul_left
      (f := fun _ : Euclidean ι => c)
  · apply Subset.trans (tsupport_smul_subset_right (fun _ : Euclidean ι => c)
      (fun x => f (diagonalScale κ x)))
    exact (tsupport_comp_subset_preimage f (scaleEquiv κ hκ).continuous).trans
      (preimage_mono hs)
  · apply (WithLp.ext_iff 2).mpr
    funext p
    cases p with
    | none =>
      change Operators.scalar (scaleJet κ hκ _) = _
      rw [scaleJet_scalar]
      apply Lp.ext
      filter_upwards [scaleUnitary_ae κ hκ (h₀.toLp f),
        (scale_quasi κ hκ).ae h₀.coeFn_toLp, h₀'.coeFn_toLp] with x hx hy hz
      change scaleUnitary κ hκ (h₀.toLp f) x = h₀'.toLp f' x
      rw [hx, hy, hz]
    | some i =>
      change Operators.gradient (scaleJet κ hκ _) i = _
      rw [scaleJet_gradient]
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (Real.sqrt (κ i) : ℂ) (scaleUnitary κ hκ ((hg i).toLp _)),
        scaleUnitary_ae κ hκ ((hg i).toLp _), (scale_quasi κ hκ).ae (hg i).coeFn_toLp,
        (hg' i).coeFn_toLp] with x h₁ h₂ h₃ h₄
      change ((Real.sqrt (κ i) : ℂ) • scaleUnitary κ hκ ((hg i).toLp _)) x = _
      rw [h₁]
      change (Real.sqrt (κ i) : ℂ) * scaleUnitary κ hκ ((hg i).toLp _) x =
        (hg' i).toLp (euclideanDerivative ι f' i) x
      rw [h₂, h₃, h₄, scaleDerivative κ hκ hf c i]

theorem scale_formDomain (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) {u : Operators.FormJet (EuclideanL2 ι) ι}
    (hu : u ∈ euclideanFormDomain ι G) :
    scaleJet κ hκ u ∈ euclideanFormDomain ι (scaledDomain κ G) :=
  map_mem_closure (scaleJet κ hκ).continuous hu (fun _ h => scale_smoothJet κ hκ G h)

theorem scale_formEnergy (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (u : Operators.FormJet (EuclideanL2 ι) ι) :
    scalarForm (euclideanLaw ι) (fun _ => 1) (fun _ => 0) (scaleJet κ hκ u) =
      scalarForm (euclideanLaw ι) κ (fun _ => 0) u := by
  simp only [scalarForm, zero_mul, integral_zero, add_zero, one_mul, scaleJet_gradient,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    LinearIsometryEquiv.norm_map, mul_pow, Real.sq_sqrt (hκ _).le]

end SFLean.Full.W.HFKA04
