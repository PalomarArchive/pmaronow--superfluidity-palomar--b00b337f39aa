module

public import SFLean.W.F2LTO010.Pointwise
public import SFLean.W.F2LTO010.SumBounds

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2LTO010
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem FreeTrialCutoffStatementV2_holds (sc : SFLean.Skeleton.Spatial) :
    SFLean.Full.Fix2.LTOR.FreeTrialCutoffStatementV2 sc := by
  classical
  intro hsc
  obtain ⟨C,c,hC,hc,hlarge⟩ := large_density_trial sc hsc
  refine ⟨14*C,c,by positivity,hc,?_⟩
  intro t ht
  obtain ⟨B,hB,hbound⟩ := hlarge t ht.1
  let Q := 2*(1+windowConstant sc.b0)+B^12
  have hK := windowConstant_nonneg sc.b0
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨7*Q,by positivity,?_⟩
  intro p hp hpsc hpt s hs v
  have hDp : 0 < D p := by have hh := hp.2.2.2.1; linarith
  have hpow : 0 ≤ D p^(-12:ℝ) := Real.rpow_nonneg hDp.le _
  let E := 2*C*Real.exp (-c/t)+Q*D p^(-12:ℝ)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hpoint (i : Row p) (hi : i ∈ sourceRows p s v) (w : Cell p)
      (hw : w ∈ targets p v) (u : R3) (hu : u ∈ targetBoxV2 p v w) :
      (trialLawV2 p s v i u) {ω | ¬cutoffSuccess p v ω} ≤ ENNReal.ofReal E := by
    by_cases hBD : B ≤ D p
    · have hh := hbound p hp hpsc hpt hBD s v i (Finset.mem_filter.mp hi).2 w hw u hu
      apply hh.trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp [E,Q]
      nlinarith [mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ B) 12) hpow]
    · have hDB : D p ≤ B := (lt_of_not_ge hBD).le
      have hnatpow : D p^12 ≤ B^12 := pow_le_pow_left₀ hDp.le hDB 12
      have hneg : D p^(-12:ℝ) = (D p^12)⁻¹ := by
        rw [Real.rpow_neg hDp.le]
        exact congrArg (fun x : ℝ => x⁻¹) (Real.rpow_natCast (D p) 12)
      have hone : 1 ≤ B^12*D p^(-12:ℝ) := by
        rw [hneg]
        calc
          (1 : ℝ) = D p^12*(D p^12)⁻¹ :=
            (mul_inv_cancel₀ (pow_ne_zero 12 hDp.ne')).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hnatpow
            (inv_nonneg.mpr (pow_nonneg (hDp.le) 12))
      have h1E : 1 ≤ E := by
        have hexp : 0 ≤ 2*C*Real.exp (-c/t) := by positivity
        have hpart : 0 ≤ 2*(1+windowConstant sc.b0)*D p^(-12:ℝ) := by positivity
        dsimp [E,Q]
        nlinarith
      apply (trialFailure_le_one p s v i u (cutoffSuccess p v)).trans
      calc
        (1 : ℝ≥0∞) = ENNReal.ofReal (1 : ℝ) := by norm_num
        _ ≤ _ := ENNReal.ofReal_le_ofReal h1E
  calc
    _ ≤ ENNReal.ofReal (7*E*(sourceRows p s v).card) :=
      failureSum_bound p s v (fun _ ω => cutoffSuccess p v ω) E hE hpoint
    _ = _ := by
      congr 1
      dsimp [E]
      ring

end SFLean.Full.W.F2LTO010
