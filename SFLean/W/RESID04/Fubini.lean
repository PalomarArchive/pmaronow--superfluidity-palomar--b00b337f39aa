module

public import SFLean.W.RESID04.Rows

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID04

open SFLean.Full.Thermal.Energy

theorem family_product_integrable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν ρ : Measure B) [SFinite μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {a : A × B → ℂ} (hν : MemLp a 2 (μ.prod ν)) (hρ : MemLp a 2 (μ.prod ρ)) :
    Integrable (fun P : A × (B × B) => a (P.1, P.2.1) * star (a (P.1, P.2.2)))
      (μ.prod (ν.prod ρ)) := by
  have hleft (ν ρ : Measure B) [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
      (h : MemLp a 2 (μ.prod ν)) :
      MemLp (fun P : A × (B × B) => a (P.1, P.2.1)) 2 (μ.prod (ν.prod ρ)) := by
    exact (h.comp_fst ρ).comp_measurePreserving
      (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ ν ρ))
  have hright : MemLp (fun P : A × (B × B) => a (P.1, P.2.2)) 2
      (μ.prod (ν.prod ρ)) := by
    exact (hleft ρ ν hρ).comp_measurePreserving
      ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := ρ)))
  exact (hleft ν ρ hν).integrable_mul hright.star

theorem indicator_inner_left {g : Geometry} {j : ℕ} (u : Scalar g j)
    (s : Set (Config j)) (hs : MeasurableSet s) (hμs : configLaw g j s ≠ ⊤) :
    inner ℂ (indicatorConstLp 2 hs hμs (1 : ℂ)) u = ∫ X in s, u X ∂configLaw g j := by
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_one, mul_one]

theorem indicator_inner_right {g : Geometry} {j : ℕ} (u : Scalar g j)
    (s : Set (Config j)) (hs : MeasurableSet s) (hμs : configLaw g j s ≠ ⊤) :
    inner ℂ u (indicatorConstLp 2 hs hμs (1 : ℂ)) =
      ∫ X in s, star (u X) ∂configLaw g j := by
  rw [← inner_conj_symm, indicator_inner_left u s hs hμs, ← integral_conj]
  rfl

theorem covariance_kernel_rectangle {g : Geometry} {j : ℕ}
    {v : Config j → Jet g j} (hv : MemLp v 2 (configLaw g j))
    (hm : AEStronglyMeasurable (fun ZX : Config j × Config j => (v ZX.1).1 ZX.2)
      ((configLaw g j).prod (configLaw g j)))
    (s t : Set (Config j)) (hs : MeasurableSet s) (hμs : configLaw g j s ≠ ⊤)
    (ht : MeasurableSet t) (hμt : configLaw g j t ≠ ⊤) :
    IntegrableOn (fun P : Config j × Config j =>
      ∫ Z, (v Z).1 P.1 * star ((v Z).1 P.2) ∂configLaw g j)
      (s ×ˢ t) ((configLaw g j).prod (configLaw g j)) ∧
    (∫ P in s ×ˢ t, (∫ Z, (v Z).1 P.1 * star ((v Z).1 P.2) ∂configLaw g j)
      ∂(configLaw g j).prod (configLaw g j)) =
      ∫ Z, inner ℂ (indicatorConstLp 2 hs hμs (1 : ℂ)) (v Z).1 *
        inner ℂ (v Z).1 (indicatorConstLp 2 ht hμt (1 : ℂ)) ∂configLaw g j := by
  have := THX002.configLaw_sigmaFinite g j
  let μ := configLaw g j
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa [μ] using hμs.lt_top⟩
  have : IsFiniteMeasure (μ.restrict t) := ⟨by simpa [μ] using hμt.lt_top⟩
  have hfull : MemLp (fun ZX : Config j × Config j => (v ZX.1).1 ZX.2) 2 (μ.prod μ) :=
    (memLp_two_iff_integrable_sq_norm hm).mpr (ensemble_joint_square_integrable hv hm)
  have htriple := family_product_integrable μ (μ.restrict s) (μ.restrict t)
    (MemLp.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self) hfull)
    (MemLp.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self) hfull)
  refine ⟨?_, ?_⟩
  · simpa only [IntegrableOn, Measure.prod_restrict] using htriple.integral_prod_right
  · rw [← Measure.prod_restrict]
    rw [← integral_integral_swap htriple]
    apply integral_congr_ae
    filter_upwards with Z
    rw [indicator_inner_left, indicator_inner_right]
    exact integral_prod_mul (fun X : Config j => (v Z).1 X)
      (fun Y : Config j => star ((v Z).1 Y))

end SFLean.Full.W.RESID04
