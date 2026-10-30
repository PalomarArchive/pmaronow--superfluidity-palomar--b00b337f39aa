module

public import SFLean.Full.Contrib.DEDUP.Insertion
public import SFLean.W.ARM18.Measure
public import SFLean.W.THW008.Coordinates

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP06

open SFLean.Full.Thermal.Energy

theorem insertion_preserving (g : Geometry) (j : ℕ) :
    MeasurePreserving (ARM18.insertionEquiv j)
      ((configLaw g j).prod (pointLaw g)) (configLaw g (j+1)) := by
  let _ := THW008.pointLaw_sigmaFinite g
  let _ := THW008.configLaw_sigmaFinite g j
  exact (measurePreserving_piFinSuccAbove
    (fun _ : Fin (j+1) => pointLaw g) 0).symm.comp
      Measure.measurePreserving_swap

theorem integrable_cons {g : Geometry} {j : ℕ}
    {f : Config (j+1) → ℝ} (hf : Integrable f (configLaw g (j+1))) :
    Integrable (fun z : Config j × Point => f (Fin.cons z.2 z.1))
      ((configLaw g j).prod (pointLaw g)) := by
  simpa only [Function.comp_def, ARM18.insertionEquiv_apply] using
    ((insertion_preserving g j).integrable_comp_emb
      (ARM18.insertionEquiv j).measurableEmbedding).mpr hf

theorem integral_cons {g : Geometry} {j : ℕ}
    {f : Config (j+1) → ℝ} (hf : Integrable f (configLaw g (j+1))) :
    (∫ Y, f Y ∂configLaw g (j+1)) =
      ∫ X, ∫ y, f (Fin.cons y X) ∂pointLaw g ∂configLaw g j := by
  let _ := THW008.pointLaw_sigmaFinite g
  let _ := THW008.configLaw_sigmaFinite g j
  rw [← (insertion_preserving g j).integral_comp
    (ARM18.insertionEquiv j).measurableEmbedding]
  simpa only [ARM18.insertionEquiv_apply] using integral_prod
    (fun z : Config j × Point => f (Fin.cons z.2 z.1)) (integrable_cons hf)

theorem ae_cons {g : Geometry} {j : ℕ} {P : Config (j+1) → Prop}
    (hP : ∀ᵐ Y ∂configLaw g (j+1), P Y) :
    ∀ᵐ X ∂configLaw g j, ∀ᵐ y ∂pointLaw g, P (Fin.cons y X) := by
  let _ := THW008.pointLaw_sigmaFinite g
  let _ := THW008.configLaw_sigmaFinite g j
  simpa only [ARM18.insertionEquiv_apply] using Measure.ae_ae_of_ae_prod
    ((insertion_preserving g j).quasiMeasurePreserving.ae hP)

theorem insertionRelation_fibers {g : Geometry} {j : ℕ} {r : ℝ}
    {w : Orbital} {u : Jet g j} {v : Jet g (j+1)}
    (hv : insertionRelation r w u v) :
    ∀ᵐ X ∂configLaw g j, ∀ᵐ y ∂pointLaw g,
      v.1 (Fin.cons y X) = u.1 X * (normalizedOrbital g r w X y : ℂ) := by
  simpa only [Fin.tail_cons, Fin.cons_zero] using ae_cons hv

theorem insertion_marginal {g : Geometry} {j : ℕ} {r : ℝ}
    {w : Orbital} (hw : orbitalValid g w) {u : Jet g j} {v : Jet g (j+1)}
    (hv : insertionRelation r w u v)
    (hmass : ∀ᵐ X ∂configLaw g j, u.1 X ≠ 0 → 3/4 ≤ fiberMass g r w X) :
    ∀ᵐ X ∂configLaw g j,
      Integrable (fun y => ‖v.1 (Fin.cons y X)‖^2) (pointLaw g) ∧
      (∫ y, ‖v.1 (Fin.cons y X)‖^2 ∂pointLaw g) = ‖u.1 X‖^2 := by
  filter_upwards [insertionRelation_fibers hv, hmass] with X hX hm
  have he : (fun y => ‖v.1 (Fin.cons y X)‖^2) =ᵐ[pointLaw g]
      (fun y => ‖u.1 X‖^2 * normalizedOrbital g r w X y ^ 2) := by
    filter_upwards [hX] with y hy
    rw [hy, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hi := (THW036.normalizedOrbital_sq_integrable g r w hw X).const_mul (‖u.1 X‖^2)
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul]
  by_cases hzero : u.1 X = 0
  · simp [hzero]
  · rw [THW036.normalizedOrbital_sq_integral_eq_one g r w X (hm hzero), mul_one]

theorem insertion_norm_of_marginal {g : Geometry} {j : ℕ}
    {u : Jet g j} {v : Jet g (j+1)}
    (hmarg : ∀ᵐ X ∂configLaw g j,
      (∫ y, ‖v.1 (Fin.cons y X)‖^2 ∂pointLaw g) = ‖u.1 X‖^2) :
    ‖v.1‖ = ‖u.1‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← ARM18.scalar_norm_sq_integral, ← ARM18.scalar_norm_sq_integral,
    integral_cons ((Lp.memLp v.1).integrable_norm_pow (by norm_num)),
    integral_congr_ae hmarg]

end SFLean.Full.W.DEDUP06
