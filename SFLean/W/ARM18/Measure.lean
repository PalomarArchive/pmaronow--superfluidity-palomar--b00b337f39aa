module

public import SFLean.Full.Contrib.ARM.Insertion
public import SFLean.W.THW036.Fiber
public import SFLean.W.THW039.Algebra
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM18

open SFLean.Full.Thermal.Energy

theorem torusPointFinite (L : OAI.HardSphere.Length) :
    IsFiniteMeasure (pointLaw (.torus L)) :=
  ⟨by rw [SFLean.Full.W.THW051.torus_pointLaw_univ]; exact ENNReal.ofReal_lt_top⟩

theorem torusConfigFinite (L : OAI.HardSphere.Length) (j : ℕ) :
    IsFiniteMeasure (configLaw (.torus L) j) := by
  letI := torusPointFinite L
  unfold configLaw
  infer_instance

def insertionEquiv (j : ℕ) : Config j × Point ≃ᵐ Config (j+1) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => Point) 0).symm

theorem insertionEquiv_apply (j : ℕ) (z : Config j × Point) :
    insertionEquiv j z = Fin.cons z.2 z.1 := by
  simp [insertionEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Fin.insertNth_zero']
  exact ⟨rfl, rfl⟩

theorem insertion_preserving (L : OAI.HardSphere.Length) (j : ℕ) :
    MeasurePreserving (insertionEquiv j)
      ((configLaw (.torus L) j).prod (pointLaw (.torus L)))
      (configLaw (.torus L) (j+1)) := by
  letI := torusPointFinite L
  letI := torusConfigFinite L j
  exact (measurePreserving_piFinSuccAbove
    (fun _ : Fin (j+1) => pointLaw (.torus L)) 0).symm.comp
      Measure.measurePreserving_swap

theorem integrable_cons {L : OAI.HardSphere.Length} {j : ℕ}
    {f : Config (j+1) → ℝ} (hf : Integrable f (configLaw (.torus L) (j+1))) :
    Integrable (fun z : Config j × Point => f (Fin.cons z.2 z.1))
      ((configLaw (.torus L) j).prod (pointLaw (.torus L))) := by
  simpa only [Function.comp_def, insertionEquiv_apply] using
    ((insertion_preserving L j).integrable_comp_emb
      (insertionEquiv j).measurableEmbedding).mpr hf

theorem integral_cons {L : OAI.HardSphere.Length} {j : ℕ}
    {f : Config (j+1) → ℝ} (hf : Integrable f (configLaw (.torus L) (j+1))) :
    (∫ Y, f Y ∂configLaw (.torus L) (j+1)) =
      ∫ X, ∫ y, f (Fin.cons y X) ∂pointLaw (.torus L) ∂configLaw (.torus L) j := by
  letI := torusPointFinite L
  letI := torusConfigFinite L j
  rw [← (insertion_preserving L j).integral_comp
    (insertionEquiv j).measurableEmbedding]
  simpa only [insertionEquiv_apply] using integral_prod
    (fun z : Config j × Point => f (Fin.cons z.2 z.1)) (integrable_cons hf)

theorem scalar_norm_sq_integral {g : Geometry} {j : ℕ} (u : Scalar g j) :
    (∫ X, ‖u X‖^2 ∂configLaw g j) = ‖u‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (Eventually.of_forall fun X =>
    norm_sq_eq_re_inner (𝕜 := ℂ) (u X))

theorem insertionRelation_fibers {L : OAI.HardSphere.Length} {j : ℕ} {r : ℝ}
    {w : Orbital} {u : Jet (.torus L) j} {v : Jet (.torus L) (j+1)}
    (hv : insertionRelation r w u v) :
    ∀ᵐ X ∂configLaw (.torus L) j, ∀ᵐ y ∂pointLaw (.torus L),
      v.1 (Fin.cons y X) = u.1 X * (normalizedOrbital (.torus L) r w X y : ℂ) := by
  letI := torusPointFinite L
  letI := torusConfigFinite L j
  have h := Measure.ae_ae_of_ae_prod
    ((insertion_preserving L j).quasiMeasurePreserving.ae hv)
  simpa only [insertionEquiv_apply, Fin.tail_cons, Fin.cons_zero] using h

theorem insertion_marginal {L : OAI.HardSphere.Length} {j : ℕ} {r : ℝ}
    {w : Orbital} (hw : orbitalValid (.torus L) w) {u : Jet (.torus L) j}
    {v : Jet (.torus L) (j+1)} (hv : insertionRelation r w u v)
    (hmass : ∀ᵐ X ∂configLaw (.torus L) j,
      u.1 X ≠ 0 → 3/4 ≤ fiberMass (.torus L) r w X) :
    ∀ᵐ X ∂configLaw (.torus L) j,
      Integrable (fun y => ‖v.1 (Fin.cons y X)‖^2) (pointLaw (.torus L)) ∧
      (∫ y, ‖v.1 (Fin.cons y X)‖^2 ∂pointLaw (.torus L)) = ‖u.1 X‖^2 := by
  filter_upwards [insertionRelation_fibers hv, hmass] with X hX hm
  have he : (fun y => ‖v.1 (Fin.cons y X)‖^2) =ᵐ[pointLaw (.torus L)]
      (fun y => ‖u.1 X‖^2 * normalizedOrbital (.torus L) r w X y ^ 2) := by
    filter_upwards [hX] with y hy
    rw [hy, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hi := (SFLean.Full.W.THW036.normalizedOrbital_sq_integrable
    (.torus L) r w hw X).const_mul (‖u.1 X‖^2)
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul]
  by_cases hzero : u.1 X = 0
  · simp [hzero]
  · rw [SFLean.Full.W.THW036.normalizedOrbital_sq_integral_eq_one
      (.torus L) r w X (hm hzero), mul_one]

theorem insertion_norm_of_marginal {L : OAI.HardSphere.Length} {j : ℕ}
    {u : Jet (.torus L) j} {v : Jet (.torus L) (j+1)}
    (hmarg : ∀ᵐ X ∂configLaw (.torus L) j,
      (∫ y, ‖v.1 (Fin.cons y X)‖^2 ∂pointLaw (.torus L)) = ‖u.1 X‖^2) :
    ‖v.1‖ = ‖u.1‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← scalar_norm_sq_integral, ← scalar_norm_sq_integral,
    integral_cons ((Lp.memLp v.1).integrable_norm_pow (by norm_num)),
    integral_congr_ae hmarg]

end SFLean.Full.W.ARM18
