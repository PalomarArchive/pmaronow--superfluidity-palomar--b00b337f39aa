module

public import SFLean.W.UFK28O.FreeUnfold
public import SFLean.Full.Contrib.UFK28S.KernelEstimates

@[expose] public section

/-! Proof of UFK28S's free periodic coefficient limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.UFK28O

open Operators Contrib.BHYP Contrib.HFKA UFK07S UFK21S

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)

theorem diagScale_basis (κ : ι → ℝ) (p : ι) :
    diagScale ι κ (EuclideanSpace.basisFun ι ℝ p) =
      Real.sqrt (κ p) • (Pi.single p (1 : ℝ) : ι → ℝ) := by
  funext i
  rw [diagScale_apply]
  by_cases h : i = p
  · subst h
    simp
  · simp [h]

omit [Fintype ι] [DecidableEq ι] in
theorem hess_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℂ) (X v : E) (c : ℝ) :
    hess F X (c • v) = ((c ^ 2 : ℝ) : ℂ) * hess F X v := by
  unfold hess
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, Complex.real_smul]
  push_cast
  ring

theorem gaussAverage_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Euclidean ι →L[ℝ] E) {F : E → ℂ} (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B) (X : E) (t : ℝ) :
    ‖gaussAverage D F X t‖ ≤ B := by
  unfold gaussAverage
  have h := norm_integral_le_of_norm_le_const (μ := stdGaussian (Euclidean ι))
    (Eventually.of_forall fun Z => hB (X + Real.sqrt (2 * t) • D Z))
  simpa using h

theorem freeAction_measurable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    {f : Periodic ι L → ℂ} (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z))) :
    Measurable (fun x => gaussAverage (diagScale ι κ) (fun z => f (periodicProject ι L z))
      (periodicRepresentative ι L x) t.val) := by
  have := HFKA06.periodicLaw_finite ι L
  have h : Measurable (fun x => ∫ y, periodicKernel ι L κ univ (fun _ => 0) t x y * f y
      ∂periodicLaw ι L) :=
    ((HFKA06.measurable_periodicKernel_zero ι L κ hκ univ isOpen_univ t).mul
      ((UFK28S.periodic_smooth_continuous ι L hf).measurable.comp measurable_snd)).stronglyMeasurable
        |>.integral_prod_right' |>.measurable
  convert h using 1
  funext x
  exact (freeAction_eq ι L κ hκ t hf x).symm

theorem free_pair_integral (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    {f : Periodic ι L → ℂ} (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z)))
    (hfm : MemLp f 2 (periodicLaw ι L)) (g : PeriodicL2 ι L) :
    (∫ z, kernelPair (periodicLaw ι L) (periodicKernel ι L κ univ (fun _ => 0) t)
      (hfm.toLp f) g z ∂((periodicLaw ι L).prod (periodicLaw ι L))) =
      ∫ x, star (g x) * gaussAverage (diagScale ι κ) (fun z => f (periodicProject ι L z))
        (periodicRepresentative ι L x) t.val ∂periodicLaw ι L := by
  have := HFKA06.periodicLaw_finite ι L
  rw [integral_prod _ (HFKA06.kernelPair_zero_integrable ι L κ hκ univ isOpen_univ t _ g)]
  congr 1
  funext x
  simp only [kernelPair]
  rw [← freeAction_eq ι L κ hκ t hf x, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hfm.coeFn_toLp] with y hy
  rw [hy, mul_assoc]

theorem inner_toLp_left {f : Periodic ι L → ℂ} (hfm : MemLp f 2 (periodicLaw ι L))
    (g : PeriodicL2 ι L) :
    inner ℂ (hfm.toLp f) g = ∫ x, star (f x) * g x ∂periodicLaw ι L := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hfm.coeFn_toLp] with x hx
  simp [hx, mul_comm]

theorem inner_left_ae {u : PeriodicL2 ι L} {φ : Periodic ι L → ℂ}
    (hu : (u : Periodic ι L → ℂ) =ᵐ[periodicLaw ι L] φ) (g : PeriodicL2 ι L) :
    inner ℂ u g = ∫ x, star (φ x) * g x ∂periodicLaw ι L := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  simp [hx, mul_comm]

theorem freeCoefficient_eq (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    {f : Periodic ι L → ℂ} (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z)))
    (hfm : MemLp f 2 (periodicLaw ι L)) (g : PeriodicL2 ι L) (n : ℕ) :
    Contrib.UFK28S.freeCoefficient ι L κ (hfm.toLp f) g n =
      ∫ x, star ((bufferTime n)⁻¹ • (f x - gaussAverage (diagScale ι κ)
        (fun z => f (periodicProject ι L z)) (periodicRepresentative ι L x) (bufferTime n))) *
          g x ∂periodicLaw ι L := by
  have := HFKA06.periodicLaw_finite ι L
  set a : Periodic ι L → ℂ := fun x => gaussAverage (diagScale ι κ)
    (fun z => f (periodicProject ι L z)) (periodicRepresentative ι L x) (bufferTime n)
    with ha_def
  obtain ⟨B, hB⟩ := lift_bound ι L hf
  have ham : Measurable a := freeAction_measurable ι L κ hκ ⟨bufferTime n, W.HFKA.bufferTime_pos n⟩ hf
  have haL : MemLp a 2 (periodicLaw ι L) :=
    MemLp.of_bound ham.aestronglyMeasurable B
      (Eventually.of_forall fun x => gaussAverage_bound ι _ B hB _ _)
  have hi1 : Integrable (fun x => star (f x) * g x) (periodicLaw ι L) :=
    hfm.star.integrable_mul (Lp.memLp g)
  have hi2 : Integrable (fun x => star (a x) * g x) (periodicLaw ι L) :=
    haL.star.integrable_mul (Lp.memLp g)
  unfold Contrib.UFK28S.freeCoefficient
  rw [free_pair_integral ι L κ hκ ⟨bufferTime n, W.HFKA.bufferTime_pos n⟩ hf hfm g,
    inner_toLp_left ι L hfm g]
  have hstar : star (∫ x, star (g x) * a x ∂periodicLaw ι L) =
      ∫ x, star (a x) * g x ∂periodicLaw ι L := by
    rw [← starRingEnd_apply, ← integral_conj]
    congr 1
    funext x
    simp [mul_comm]
  change ((bufferTime n)⁻¹ : ℂ) * ((∫ x, star (f x) * g x ∂periodicLaw ι L) -
    star (∫ x, star (g x) * a x ∂periodicLaw ι L)) = _
  rw [hstar, ← integral_sub hi1 hi2, ← integral_const_mul]
  congr 1
  funext x
  rw [Complex.real_smul, star_mul', star_sub]
  simp only [Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

theorem PeriodicFreeCoefficientStatement_holds :
    Contrib.UFK28S.PeriodicFreeCoefficientStatement := by
  intro ι _ _ L κ hκ f hf hfm g
  have := HFKA06.periodicLaw_finite ι L
  set F : (ι → ℝ) → ℂ := fun z => f (periodicProject ι L z) with hF_def
  obtain ⟨B, hB⟩ := lift_bound ι L hf
  obtain ⟨C, hC, hdd⟩ := lift_second_bound ι L hf
  obtain ⟨M, hM, hgen⟩ := generator_bound hf B hB C hC hdd (diagScale ι κ)
  have hlim := laplacianLp_ae ι L κ hf
  rw [inner_left_ae ι L hlim g]
  have hfx (x : Periodic ι L) : f x = F (periodicRepresentative ι L x) := by
    simp only [hF_def, UFK29.periodicProject_representative]
  rw [show Contrib.UFK28S.freeCoefficient ι L κ (hfm.toLp f) g = _ from
    funext (freeCoefficient_eq ι L κ hκ hf hfm g)]
  have hgi : Integrable (fun x => ‖g x‖) (periodicLaw ι L) :=
    ((Lp.memLp g).integrable one_le_two).norm
  refine tendsto_integral_of_dominated_convergence (fun x => M * ‖g x‖) (fun n => ?_)
    (hgi.const_mul M) (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · have ham := freeAction_measurable ι L κ hκ ⟨bufferTime n, W.HFKA.bufferTime_pos n⟩ hf
    exact ((continuous_star.measurable.comp
      (((UFK28S.periodic_smooth_continuous ι L hf).measurable.sub ham).const_smul
        ((bufferTime n)⁻¹))).mul (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable
  · rw [norm_mul, norm_star, hfx]
    exact mul_le_mul_of_nonneg_right (hgen _ (W.HFKA.bufferTime_pos n) _) (norm_nonneg _)
  · have ht := generator_tendsto hf B hB C hC hdd (diagScale ι κ)
      (periodicRepresentative ι L x)
    have hlap : -∑ p : ι, hess F (periodicRepresentative ι L x)
        (diagScale ι κ (EuclideanSpace.basisFun ι ℝ p)) = lapFun ι L κ f x := by
      rw [lapFun]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      rw [diagScale_basis, hess_smul, Real.sq_sqrt (hκ p).le]
    rw [hlap] at ht
    rw [hfx x]
    exact (ht.star).mul_const (g x)

end SFLean.Full.W.UFK28O
