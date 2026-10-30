module

public import SFLean.W.F2LTO010.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2LTO010
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem trialFailure_le_one (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (i : Row p) (u : R3) (Q : RowPath p → Prop) :
    (trialLawV2 p s v i u) {ω | ¬Q ω} ≤ 1 := by
  letI := trialLaw_probability p s v i u
  exact prob_le_one

theorem failureSum_bound (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (Q : Row p → RowPath p → Prop) (E : ℝ) (hE : 0 ≤ E)
    (h : ∀ i ∈ sourceRows p s v, ∀ w ∈ targets p v, ∀ u ∈ targetBoxV2 p v w,
      (trialLawV2 p s v i u) {ω | ¬Q i ω} ≤ ENNReal.ofReal E) :
    failureSumV2 p s v Q ≤ ENNReal.ofReal (7*E*(sourceRows p s v).card) := by
  classical
  have hs : failureSumV2 p s v Q ≤
      ∑ _i ∈ sourceRows p s v, ∑ _w ∈ targets p v, ENNReal.ofReal E := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro w hw
    calc
      _ ≤ ∫⁻ _u in targetBoxV2 p v w, ENNReal.ofReal E ∂euclideanLebesgue := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (targetBox_measurable p v w)] with u hu
        exact h i hi w hw u hu
      _ = _ := by simp [targetBox_mass]
  have hcard : ((targets p v).card : ℝ≥0∞) ≤ 7 := by
    exact_mod_cast targets_card_le p v
  calc
    _ ≤ ∑ _i ∈ sourceRows p s v, ∑ _w ∈ targets p v, ENNReal.ofReal E := hs
    _ = ((sourceRows p s v).card : ℝ≥0∞)*((targets p v).card : ℝ≥0∞)*ENNReal.ofReal E := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ((sourceRows p s v).card : ℝ≥0∞)*7*ENNReal.ofReal E :=
      mul_le_mul' (mul_le_mul' le_rfl hcard) le_rfl
    _ = _ := by
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_natCast,
        ENNReal.ofReal_ofNat]
      ring

end SFLean.Full.W.F2LTO010
