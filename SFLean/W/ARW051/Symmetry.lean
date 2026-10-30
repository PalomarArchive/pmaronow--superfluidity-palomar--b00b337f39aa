module

public import SFLean.Full.Area.SeriesNodes
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.ARW051

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem standardVectorLaw_probability : IsProbabilityMeasure standardVectorLaw := by
  unfold standardVectorLaw
  infer_instance

theorem detailLaw_probability (m : ℕ) : IsProbabilityMeasure (detailLaw m) := by
  have := standardVectorLaw_probability
  unfold detailLaw
  infer_instance

theorem standardVectorLaw_neg :
    MeasurePreserving (fun v : R3 => -v) standardVectorLaw standardVectorLaw := by
  have hscalar : MeasurePreserving (fun x : ℝ => -x)
      (ProbabilityTheory.gaussianReal 0 1) (ProbabilityTheory.gaussianReal 0 1) :=
    ⟨measurable_neg, by simp [ProbabilityTheory.gaussianReal_map_neg]⟩
  have hpi : MeasurePreserving (fun x : Fin 3 → ℝ => -x)
      (Measure.pi fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 1)
      (Measure.pi fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 1) :=
    measurePreserving_pi _ _ (fun _ => hscalar)
  refine ⟨measurable_neg, ?_⟩
  unfold standardVectorLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change (Measure.pi fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 1).map
    ((WithLp.toLp 2) ∘ (fun x : Fin 3 → ℝ => -x)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), hpi.map_eq]

theorem detailLaw_neg (m : ℕ) :
    MeasurePreserving (fun d : Fin (2^m) → R3 => -d) (detailLaw m) (detailLaw m) := by
  have := standardVectorLaw_probability
  exact measurePreserving_pi _ _ (fun _ => standardVectorLaw_neg)

theorem integral_odd_detail {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (m : ℕ)
    (f : α × (Fin (2^m) → R3) → ℝ)
    (hf : Integrable f (μ.prod (detailLaw m)))
    (hodd : ∀ a d, f (a, -d) = -f (a, d)) :
    (∫ p, f p ∂μ.prod (detailLaw m)) = 0 := by
  have := detailLaw_probability m
  have hp := (MeasurePreserving.id μ).prod (detailLaw_neg m)
  have heq := integral_map hp.aemeasurable
    (hp.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [hp.map_eq] at heq
  have hneg : (∫ p, f p ∂μ.prod (detailLaw m)) =
      -(∫ p, f p ∂μ.prod (detailLaw m)) := by
    change (∫ p, f p ∂μ.prod (detailLaw m)) =
      ∫ p, f (p.1, -p.2) ∂μ.prod (detailLaw m) at heq
    simpa only [hodd, integral_neg] using heq
  linarith

theorem cross3_neg_left (v w : R3) : cross3 (-v) w = -cross3 v w := by
  change WithLp.toLp 2 (crossProduct (- (fun i => v i)) (fun i => w i)) = _
  rw [map_neg, LinearMap.neg_apply, WithLp.toLp_neg]
  rfl

theorem continuous_cross3 : Continuous (fun p : R3 × R3 => cross3 p.1 p.2) := by
  change Continuous ((WithLp.toLp 2) ∘
    (fun p : R3 × R3 => crossProduct (fun i => p.1 i) (fun i => p.2 i)))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [cross_apply] <;> fun_prop

def blockIncrement (m : ℕ) (F : (Head m → ℝ) → (Fin (2^m) → R3))
    (p : (Head m → ℝ) × (Fin (2^m) → R3)) : R3 :=
  (amplitude m / 2) • ∑ k : Fin (2^m), cross3 (p.2 k) (F p.1 k)

theorem blockIncrement_measurable (m : ℕ)
    (F : (Head m → ℝ) → (Fin (2^m) → R3)) (hF : Measurable F) :
    Measurable (blockIncrement m F) := by
  have hc (k : Fin (2^m)) : Measurable
      (fun p : (Head m → ℝ) × (Fin (2^m) → R3) =>
        cross3 (p.2 k) (F p.1 k)) := by
    apply continuous_cross3.measurable.comp
      (f := fun p : (Head m → ℝ) × (Fin (2^m) → R3) => (p.2 k, F p.1 k))
    exact ((measurable_pi_apply k).comp measurable_snd).prodMk
      ((measurable_pi_apply k).comp (hF.comp measurable_fst))
  exact (Finset.measurable_sum Finset.univ (fun k _ => hc k)).const_smul
    (amplitude m / 2)

theorem blockIncrement_odd (m : ℕ)
    (F : (Head m → ℝ) → (Fin (2^m) → R3)) (h : Head m → ℝ)
    (d : Fin (2^m) → R3) :
    blockIncrement m F (h, -d) = -blockIncrement m F (h, d) := by
  simp only [blockIncrement, Pi.neg_apply, cross3_neg_left, Finset.sum_neg_distrib,
    smul_neg]

end SFLean.Full.W.ARW051
