module

public import SFLean.Full.Normal.WeakNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW011.Geometry
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX037
open SFLean.Full.Operators SFLean.Full.Normal

theorem finite_circle (L : Length) : IsFiniteMeasure (circleLaw L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  rw [SFLean.Full.Operators.Fix.Reuse.OPW011.circleLaw_eq]
  infer_instance

theorem finite_single (L : Length) : IsFiniteMeasure (singleLaw L) := by
  let := finite_circle L
  unfold singleLaw
  infer_instance

theorem finite_torus (n : ℕ) (L : Length) : IsFiniteMeasure (torusLaw n L) := by
  let := finite_circle L
  unfold torusLaw
  infer_instance

def insertionEquiv (n : ℕ) (L : Length) :
    Configuration n L × Torus L ≃ᵐ Configuration (n + 1) L :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Torus L) 0).symm

theorem insertionEquiv_apply (n : ℕ) (L : Length) (z : Configuration n L × Torus L) :
    insertionEquiv n L z = insert z.1 z.2 := by
  simp [insertionEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Fin.insertNth_zero', SFLean.Full.Normal.insert]
  exact ⟨rfl, rfl⟩

theorem insertion_preserving (n : ℕ) (L : Length) :
    MeasurePreserving (insertionEquiv n L)
      ((torusLaw n L).prod (singleLaw L)) (torusLaw (n + 1) L) := by
  let := finite_single L
  let := finite_torus n L
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => singleLaw L) 0).symm
  exact h.comp Measure.measurePreserving_swap

theorem memLp_insert {n : ℕ} {L : Length} {f : Configuration (n + 1) L → ℂ}
    (hf : MemLp f 2 (torusLaw (n + 1) L)) :
    MemLp (fun z : Configuration n L × Torus L => f (insert z.1 z.2)) 2
      ((torusLaw n L).prod (singleLaw L)) := by
  simpa only [Function.comp_def, insertionEquiv_apply] using
    hf.comp_measurePreserving (insertion_preserving n L)

theorem integrable_insert {n : ℕ} {L : Length} {f : Configuration (n + 1) L → ℂ}
    (hf : Integrable f (torusLaw (n + 1) L)) :
    Integrable (fun z : Configuration n L × Torus L => f (insert z.1 z.2))
      ((torusLaw n L).prod (singleLaw L)) := by
  simpa only [Function.comp_def, insertionEquiv_apply] using
    ((insertion_preserving n L).integrable_comp_emb
      (insertionEquiv n L).measurableEmbedding).mpr hf

theorem integral_insert {n : ℕ} {L : Length} {f : Configuration (n + 1) L → ℂ}
    (hf : Integrable f (torusLaw (n + 1) L)) :
    (∫ Z, f Z ∂torusLaw (n + 1) L) =
      ∫ X, ∫ y, f (insert X y) ∂singleLaw L ∂torusLaw n L := by
  let := finite_single L
  let := finite_torus n L
  rw [← (insertion_preserving n L).integral_comp
    (insertionEquiv n L).measurableEmbedding]
  simpa only [insertionEquiv_apply] using
    integral_prod (fun z : Configuration n L × Torus L => f (insert z.1 z.2))
      (integrable_insert hf)

theorem l2_norm_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae
    (Eventually.of_forall fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm)

theorem toLp_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [l2_norm_sq]
  exact integral_congr_ae ((MemLp.coeFn_toLp hf).fun_comp (fun z : ℂ => ‖z‖ ^ 2))

theorem integral_norm_sq_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ (μ Set.univ).toReal * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let hc : MemLp (fun _ : α => (1 : ℂ)) 2 μ := memLp_const 1
  let u := hf.toLp f
  let v := hc.toLp (fun _ => (1 : ℂ))
  have hi : inner ℂ v u = ∫ x, f x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hc] with x hx hc'
    change inner ℂ (v x) (u x) = f x
    rw [show u x = f x from hx, show v x = 1 from hc']
    simp
  calc
    ‖∫ x, f x ∂μ‖ ^ 2 = ‖inner ℂ v u‖ ^ 2 := by rw [hi]
    _ ≤ (‖v‖ * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) v u) 2
    _ = (μ Set.univ).toReal * ∫ x, ‖f x‖ ^ 2 ∂μ := by
      rw [mul_pow, toLp_norm_sq hc, toLp_norm_sq hf]
      simp [measureReal_def]

theorem fiber_memLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [IsFiniteMeasure ν]
    {h : α × β → ℂ} (hh : MemLp h 2 (μ.prod ν)) :
    MemLp (fun x => ∫ y, h (x, y) ∂ν) 2 μ := by
  have hm := hh.aestronglyMeasurable.integral_prod_right'
  have hs := hh.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply Integrable.mono' (hs.integral_prod_left.const_mul (ν Set.univ).toReal)
    (hm.norm.pow 2)
  filter_upwards [hh.aestronglyMeasurable.prodMk_left, hs.prod_right_ae] with x hx hsx
  change ‖(‖∫ y, h (x, y) ∂ν‖ ^ 2 : ℝ)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact integral_norm_sq_le ν ((memLp_two_iff_integrable_sq_norm hx).mpr hsx)

theorem memLp_fiber {n : ℕ} {L : Length} {f : Configuration (n + 1) L → ℂ}
    (hf : MemLp f 2 (torusLaw (n + 1) L)) :
    MemLp (fun X => ∫ y, f (insert X y) ∂singleLaw L) 2 (torusLaw n L) := by
  let := finite_single L
  let := finite_torus n L
  exact fiber_memLp _ _ (memLp_insert hf)

theorem integrable_fiber_ae {n : ℕ} {L : Length} {f : Configuration (n + 1) L → ℂ}
    (hf : MemLp f 2 (torusLaw (n + 1) L)) :
    ∀ᵐ X ∂torusLaw n L, Integrable (fun y => f (insert X y)) (singleLaw L) := by
  let := finite_single L
  let := finite_torus n L
  exact (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (memLp_insert hf)).prod_right_ae

end SFLean.Full.W.NIX037
