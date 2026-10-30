module

public import SFLean.Full.Contrib.CRM.Insertion
public import SFLean.W.DEDUP05.Tensor
public import SFLean.W.THW036.Fiber
public import SFLean.W.THW039.Algebra
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CRM20

open SFLean.Full.Thermal.Energy

def insertionEquiv (j : ℕ) : Config j × Point ≃ᵐ Config (j+1) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => Point) 0).symm

theorem insertionEquiv_apply (j : ℕ) (z : Config j × Point) :
    insertionEquiv j z = Fin.cons z.2 z.1 := by
  simp [insertionEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Fin.insertNth_zero']
  exact ⟨rfl, rfl⟩

theorem insertion_preserving (g : Geometry) (j : ℕ) :
    MeasurePreserving (insertionEquiv j)
      ((configLaw g j).prod (pointLaw g))
      (configLaw g (j+1)) := by
  let := SFLean.Full.W.THW079.pointLaw_sigmaFinite g
  let := SFLean.Full.W.THW079.configLaw_sigmaFinite g j
  exact (measurePreserving_piFinSuccAbove
    (fun _ : Fin (j+1) => pointLaw g) 0).symm.comp
      Measure.measurePreserving_swap

theorem integrable_cons {g : Geometry} {j : ℕ}
    {f : Config (j+1) → ℝ} (hf : Integrable f (configLaw g (j+1))) :
    Integrable (fun z : Config j × Point => f (Fin.cons z.2 z.1))
      ((configLaw g j).prod (pointLaw g)) := by
  simpa only [Function.comp_def, insertionEquiv_apply] using
    ((insertion_preserving g j).integrable_comp_emb
      (insertionEquiv j).measurableEmbedding).mpr hf

theorem integral_cons {g : Geometry} {j : ℕ}
    {f : Config (j+1) → ℝ} (hf : Integrable f (configLaw g (j+1))) :
    (∫ Y, f Y ∂configLaw g (j+1)) =
      ∫ X, ∫ y, f (Fin.cons y X) ∂pointLaw g ∂configLaw g j := by
  let := SFLean.Full.W.THW079.pointLaw_sigmaFinite g
  let := SFLean.Full.W.THW079.configLaw_sigmaFinite g j
  rw [← (insertion_preserving g j).integral_comp
    (insertionEquiv j).measurableEmbedding]
  simpa only [insertionEquiv_apply] using integral_prod
    (fun z : Config j × Point => f (Fin.cons z.2 z.1)) (integrable_cons hf)

theorem scalar_norm_sq_integral {g : Geometry} {j : ℕ} (u : Scalar g j) :
    (∫ X, ‖u X‖^2 ∂configLaw g j) = ‖u‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (Eventually.of_forall fun X =>
    norm_sq_eq_re_inner (𝕜 := ℂ) (u X))

theorem insertionRelation_fibers {g : Geometry} {j : ℕ} {r : ℝ}
    {w : Orbital} {u : Jet g j} {v : Jet g (j+1)}
    (hv : insertionRelation r w u v) :
    ∀ᵐ X ∂configLaw g j, ∀ᵐ y ∂pointLaw g,
      v.1 (Fin.cons y X) = u.1 X * (normalizedOrbital g r w X y : ℂ) := by
  let := SFLean.Full.W.THW079.pointLaw_sigmaFinite g
  let := SFLean.Full.W.THW079.configLaw_sigmaFinite g j
  have h := Measure.ae_ae_of_ae_prod
    ((insertion_preserving g j).quasiMeasurePreserving.ae hv)
  simpa only [insertionEquiv_apply, Fin.tail_cons, Fin.cons_zero] using h

theorem insertion_marginal {g : Geometry} {j : ℕ} {r : ℝ}
    {w : Orbital} (hw : orbitalValid g w) {u : Jet g j}
    {v : Jet g (j+1)} (hv : insertionRelation r w u v)
    (hmass : ∀ᵐ X ∂configLaw g j,
      u.1 X ≠ 0 → 3/4 ≤ fiberMass g r w X) :
    ∀ᵐ X ∂configLaw g j,
      Integrable (fun y => ‖v.1 (Fin.cons y X)‖^2) (pointLaw g) ∧
      (∫ y, ‖v.1 (Fin.cons y X)‖^2 ∂pointLaw g) = ‖u.1 X‖^2 := by
  filter_upwards [insertionRelation_fibers hv, hmass] with X hX hm
  have he : (fun y => ‖v.1 (Fin.cons y X)‖^2) =ᵐ[pointLaw g]
      (fun y => ‖u.1 X‖^2 * normalizedOrbital g r w X y ^ 2) := by
    filter_upwards [hX] with y hy
    rw [hy, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hi := (SFLean.Full.W.THW036.normalizedOrbital_sq_integrable
    g r w hw X).const_mul (‖u.1 X‖^2)
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul]
  by_cases hzero : u.1 X = 0
  · simp [hzero]
  · rw [SFLean.Full.W.THW036.normalizedOrbital_sq_integral_eq_one
      g r w X (hm hzero), mul_one]

theorem insertion_norm_of_marginal {g : Geometry} {j : ℕ}
    {u : Jet g j} {v : Jet g (j+1)}
    (hmarg : ∀ᵐ X ∂configLaw g j,
      (∫ y, ‖v.1 (Fin.cons y X)‖^2 ∂pointLaw g) = ‖u.1 X‖^2) :
    ‖v.1‖ = ‖u.1‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← scalar_norm_sq_integral, ← scalar_norm_sq_integral,
    integral_cons ((Lp.memLp v.1).integrable_norm_pow (by norm_num)),
    integral_congr_ae hmarg]

end SFLean.Full.W.CRM20
