module

public import SFLean.Full.Contrib.WSFK.Residuals
public import SFLean.W.WSFK.BridgeCoordinates
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology Classical

namespace SFLean.Full.W.WSFK03
open SFLean.Full.Contrib.BHYP
open SFLean.Full.Defs.Paths

theorem timeLaw_probability : IsProbabilityMeasure Fix2.OP.timeLaw := by
  have hc : Measurable Fix2.OP.clampTime := by unfold Fix2.OP.clampTime; fun_prop
  constructor
  rw [Fix2.OP.timeLaw, Measure.map_apply hc MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply_univ, Operators.realLebesgue,
    OrthonormalBasis.addHaar_eq_volume, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

theorem bridgeNoise_probability (ι : Type) [Fintype ι] :
    IsProbabilityMeasure (bridgeNoiseLaw ι) := by
  unfold bridgeNoiseLaw noiseLaw
  infer_instance

theorem weight_measurable {ι : Type} [Fintype ι] (L : Operators.Length)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (V : Periodic ι L → ℝ)
    (hV : Measurable V) (t : Duration) :
    Measurable (fun p : C(Time, Periodic ι L) => pathWeight G V t p) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  let := timeLaw_probability
  have hs : MeasurableSet {p : C(Time, Periodic ι L) | ∀ s, p s ∈ G} := by
    simpa only [range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Time) hG).measurableSet
  have hc : Continuous (fun z : C(Time, Periodic ι L) × Time => z.1 z.2) := by fun_prop
  have hi : Measurable (fun p : C(Time, Periodic ι L) =>
      ∫ s, V (p s) ∂Fix2.OP.timeLaw) :=
    (hV.comp hc.measurable).stronglyMeasurable.integral_prod_right'.measurable
  exact Measurable.ite hs (measurable_const.mul hi).exp measurable_const

theorem potential_integrable {ι : Type} [Fintype ι] (L : Operators.Length)
    (V : Periodic ι L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (p : C(Time, Periodic ι L)) :
    Integrable (fun s => V (p s)) Fix2.OP.timeLaw := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  let := timeLaw_probability
  exact Integrable.of_bound (hV.comp p.continuous.measurable).aestronglyMeasurable M
    (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hM (p s))

theorem weight_nonneg {X : Type} (G : Set X) (V : X → ℝ)
    (t : Duration) (p : Time → X) : 0 ≤ pathWeight G V t p := by
  unfold pathWeight
  split <;> positivity

theorem weight_bound {X : Type} (G : Set X) (V : X → ℝ)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (t : Duration) (p : Time → X)
    (hp : Integrable (fun s => V (p s)) Fix2.OP.timeLaw) :
    ‖pathWeight G V t p‖ ≤ Real.exp (t.val * M) := by
  let := timeLaw_probability
  have hb : |∫ s, V (p s) ∂Fix2.OP.timeLaw| ≤ M := by
    have hi := (norm_integral_le_integral_norm (μ := Fix2.OP.timeLaw)
      (fun s => V (p s))).trans (integral_mono hp.norm (integrable_const M)
        (fun s => by simpa only [Real.norm_eq_abs] using hM (p s)))
    simpa only [Real.norm_eq_abs, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul] using hi
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg G V t p)]
  unfold pathWeight
  split
  · apply Real.exp_le_exp.mpr
    have hh := (neg_le_abs (∫ s, V (p s) ∂Fix2.OP.timeLaw)).trans hb
    nlinarith [t.property]
  · positivity

end SFLean.Full.W.WSFK03
