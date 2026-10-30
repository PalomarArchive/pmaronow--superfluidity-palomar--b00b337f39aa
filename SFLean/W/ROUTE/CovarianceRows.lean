module

public import SFLean.Full.Contrib.ROUTE.Covariance
public import SFLean.W.RESID04.Fubini

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.ROUTE

open SFLean.Full.Thermal.Energy

theorem kernel_joint_square_integrable {g : Geometry} {j : ℕ}
    {v : Config j → Jet g j} (hv : MemLp v 2 (configLaw g j))
    {K : Config j × Config j → ℂ}
    (hm : AEStronglyMeasurable K ((configLaw g j).prod (configLaw g j)))
    (hrep : ∀ᵐ Z ∂configLaw g j,
      (v Z).1 =ᵐ[configLaw g j] fun X => K (Z, X)) :
    Integrable (fun ZX : Config j × Config j => ‖K ZX‖ ^ 2)
      ((configLaw g j).prod (configLaw g j)) := by
  have := THX002.configLaw_sigmaFinite g j
  apply (integrable_prod_iff (hm.norm.pow 2)).mpr
  refine ⟨?_, ?_⟩
  · filter_upwards [hrep] with Z hZ
    exact (THX002.scalar_norm_sq_integrable (v Z).1).congr
      (hZ.fun_comp (fun a : ℂ => ‖a‖ ^ 2))
  · have heq : (fun Z => ∫ X, ‖‖K (Z, X)‖ ^ 2‖ ∂configLaw g j)
        =ᵐ[configLaw g j] fun Z => ‖(v Z).1‖ ^ 2 := by
      filter_upwards [hrep] with Z hZ
      simp only [norm_pow, norm_norm]
      exact (integral_congr_ae (hZ.symm.fun_comp (fun a : ℂ => ‖a‖ ^ 2))).trans
        (THW025.scalar_norm_sq_integral (v Z).1)
    exact ((memLp_two_iff_integrable_sq_norm
      (RESID04.scalar_ensemble_memLp hv).aestronglyMeasurable).mp
      (RESID04.scalar_ensemble_memLp hv)).congr heq.symm

theorem kernel_product_integrable {g : Geometry} {j : ℕ}
    {v : Config j → Jet g j} (hv : MemLp v 2 (configLaw g j))
    {K : Config j × Config j → ℂ}
    (hm : AEStronglyMeasurable K ((configLaw g j).prod (configLaw g j)))
    (hrep : ∀ᵐ Z ∂configLaw g j,
      (v Z).1 =ᵐ[configLaw g j] fun X => K (Z, X)) :
    ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      Integrable (fun Z => K (Z, X) * star (K (Z, Y))) (configLaw g j) := by
  have := THX002.configLaw_sigmaFinite g j
  have hrows : ∀ᵐ X ∂configLaw g j, MemLp (fun Z => K (Z, X)) 2
      (configLaw g j) := by
    filter_upwards [hm.prodMk_right,
      (kernel_joint_square_integrable hv hm hrep).prod_left_ae] with X hmX hX
    exact (memLp_two_iff_integrable_sq_norm hmX).mpr hX
  filter_upwards [hrows] with X hX
  filter_upwards [hrows] with Y hY
  exact hX.integrable_mul hY.star

theorem kernel_rectangle {g : Geometry} {j : ℕ}
    {v : Config j → Jet g j} (hv : MemLp v 2 (configLaw g j))
    {K : Config j × Config j → ℂ}
    (hm : AEStronglyMeasurable K ((configLaw g j).prod (configLaw g j)))
    (hrep : ∀ᵐ Z ∂configLaw g j,
      (v Z).1 =ᵐ[configLaw g j] fun X => K (Z, X))
    (s t : Set (Config j)) (hs : MeasurableSet s) (hμs : configLaw g j s ≠ ⊤)
    (ht : MeasurableSet t) (hμt : configLaw g j t ≠ ⊤) :
    IntegrableOn (fun P : Config j × Config j =>
      ∫ Z, K (Z, P.1) * star (K (Z, P.2)) ∂configLaw g j)
      (s ×ˢ t) ((configLaw g j).prod (configLaw g j)) ∧
    (∫ P in s ×ˢ t, (∫ Z, K (Z, P.1) * star (K (Z, P.2)) ∂configLaw g j)
      ∂(configLaw g j).prod (configLaw g j)) =
      ∫ Z, inner ℂ (indicatorConstLp 2 hs hμs (1 : ℂ)) (v Z).1 *
        inner ℂ (v Z).1 (indicatorConstLp 2 ht hμt (1 : ℂ)) ∂configLaw g j := by
  have := THX002.configLaw_sigmaFinite g j
  let μ := configLaw g j
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa [μ] using hμs.lt_top⟩
  have : IsFiniteMeasure (μ.restrict t) := ⟨by simpa [μ] using hμt.lt_top⟩
  have hfull : MemLp K 2 (μ.prod μ) :=
    (memLp_two_iff_integrable_sq_norm hm).mpr (kernel_joint_square_integrable hv hm hrep)
  have htriple := RESID04.family_product_integrable μ (μ.restrict s) (μ.restrict t)
    (MemLp.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self) hfull)
    (MemLp.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self) hfull)
  refine ⟨?_, ?_⟩
  · simpa only [IntegrableOn, Measure.prod_restrict] using htriple.integral_prod_right
  · rw [← Measure.prod_restrict, ← integral_integral_swap htriple]
    apply integral_congr_ae
    filter_upwards [hrep] with Z hZ
    rw [RESID04.indicator_inner_left, RESID04.indicator_inner_right]
    calc
      _ = (∫ X in s, K (Z, X) ∂configLaw g j) *
          ∫ Y in t, star (K (Z, Y)) ∂configLaw g j :=
        integral_prod_mul (fun X : Config j => K (Z, X))
          (fun Y : Config j => star (K (Z, Y)))
      _ = _ := by
        congr 1
        · exact integral_congr_ae (ae_restrict_of_ae hZ.symm)
        · exact integral_congr_ae (ae_restrict_of_ae (hZ.symm.fun_comp star))

end SFLean.Full.W.ROUTE
