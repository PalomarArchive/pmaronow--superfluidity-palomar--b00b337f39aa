module

public import SFLean.W.NIX039.WeakCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX039
open SFLean.Full.Operators SFLean.Full.Normal

theorem insert_preserving (n : ℕ) (L : Length) :
    MeasurePreserving (fun P : Configuration n L × Torus L => insert P.1 P.2)
      ((torusLaw n L).prod (singleLaw L)) (torusLaw (n + 1) L) := by
  letI := singleLaw_finite L
  letI := torusLaw_finite n L
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => singleLaw L) 0).symm
  have hs := h.comp (Measure.measurePreserving_swap (μ := torusLaw n L) (ν := singleLaw L))
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero', Function.comp_def, torusLaw, singleLaw,
    SFLean.Full.Normal.insert]
    using! hs

theorem ae_insert {n : ℕ} {L : Length} {P : Configuration (n + 1) L → Prop}
    (h : ∀ᵐ Z ∂torusLaw (n + 1) L, P Z) :
    ∀ᵐ X ∂torusLaw n L, ∀ᵐ y ∂singleLaw L, P (insert X y) := by
  letI := singleLaw_finite L
  exact Measure.ae_ae_of_ae_prod ((insert_preserving n L).quasiMeasurePreserving.ae h)

theorem asL2_coe {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : asL2 μ f =ᵐ[μ] f := by
  simp only [asL2, dif_pos hf]
  exact hf.coeFn_toLp

theorem classical_fiber_memLp {n : ℕ} {L : Length}
    {f : Configuration (n + 1) L → ℂ} {K : ℝ≥0}
    (hf : LipschitzWith K (fun Z => f (project (n + 1) L Z)))
    (p : Direction (n + 1)) (X : Configuration n L) :
    MemLp (fun y => torusDerivative (n + 1) L f p (insert X y)) 2 (singleLaw L) := by
  letI := singleLaw_finite L
  apply MemLp.of_bound
    ((torusDerivative_measurable (n + 1) L f p).comp
      ((insert_preserving n L).measurable.comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable K
  exact Eventually.of_forall fun y => torusDerivative_bound hf p (insert X y)

theorem classical_fiber_integral_memLp {n : ℕ} {L : Length}
    {f : Configuration (n + 1) L → ℂ} {K : ℝ≥0}
    (hf : LipschitzWith K (fun Z => f (project (n + 1) L Z)))
    (p : Direction (n + 1)) :
    MemLp (fun X => ∫ y, torusDerivative (n + 1) L f p (insert X y) ∂singleLaw L)
      2 (torusLaw n L) := by
  letI := singleLaw_finite L
  letI := torusLaw_finite n L
  have hm : Measurable (fun P : Configuration n L × Torus L =>
      torusDerivative (n + 1) L f p (insert P.1 P.2)) :=
    (torusDerivative_measurable (n + 1) L f p).comp
      (insert_preserving n L).measurable
  apply MemLp.of_bound hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    ((K : ℝ) * (singleLaw L).real univ)
  exact Eventually.of_forall fun X => norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun y => torusDerivative_bound hf p (insert X y))

theorem gradient_fiber_memLp (hu : WeakGradientUniqueStatement)
    {n : ℕ} {L : Length} {f : Configuration (n + 1) L → ℂ} {K : ℝ≥0}
    {g : Direction (n + 1) → TorusL2 (n + 1) L}
    (hf : LipschitzWith K (fun Z => f (project (n + 1) L Z)))
    (hg : HasWeakGradient (n + 1) L f g) :
    ∀ᵐ X ∂torusLaw n L, ∀ p,
      MemLp (fun y => g p (insert X y)) 2 (singleLaw L) := by
  filter_upwards [ae_insert (weakGradient_eq_torusDerivative hu hf hg)] with X hX
  intro p
  exact MemLp.ae_eq (hX.mono fun y hy => (hy p).symm) (classical_fiber_memLp hf p X)

theorem gradient_fiber_integral_memLp (hu : WeakGradientUniqueStatement)
    {n : ℕ} {L : Length} {f : Configuration (n + 1) L → ℂ} {K : ℝ≥0}
    {g : Direction (n + 1) → TorusL2 (n + 1) L}
    (hf : LipschitzWith K (fun Z => f (project (n + 1) L Z)))
    (hg : HasWeakGradient (n + 1) L f g) (p : Direction (n + 1)) :
    MemLp (fun X => ∫ y, g p (insert X y) ∂singleLaw L) 2 (torusLaw n L) := by
  apply (memLp_congr_ae ?_).1 (classical_fiber_integral_memLp hf p)
  filter_upwards [ae_insert (weakGradient_eq_torusDerivative hu hf hg)] with X hX
  exact integral_congr_ae (hX.mono fun y hy => (hy p).symm)

end SFLean.Full.W.NIX039
