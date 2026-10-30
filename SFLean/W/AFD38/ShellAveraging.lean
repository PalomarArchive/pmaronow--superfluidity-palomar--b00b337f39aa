module

public import SFLean.W.AFD38.MaskCosts
public import SFLean.W.AFD38.LinearAverage

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD38
open Thermal.Energy Thermal.Spatial

theorem averaged_envelope {p : Parameters} {b a B E C : ℝ}
    (hp : spatialRegime p b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hs : Fix2.THM1.ShellPenaltyAtStatementV2 p b a B E C)
    (A : Finset Site) (hA : A.Nonempty) (hv : sitesValid p.geometry A)
    (j : ℕ) (hj : j ≤ p.N) (W : Point → ℝ) (hW : smallField W)
    (σ : State p.geometry j) (hσ : stateValid (radius p) univ σ)
    (hk : finiteKinetic σ) :
    a*radius p*(Real.exp (-1)*expect σ (weightedPairs p.geometry A)) +
      a*p.alpha*b⁻¹^3*(Real.exp (-8)*expect σ (localizedClose p.geometry A (scale p b))) -
      (B+C)*p.alpha*(∫ h, expect σ (shellCount p.geometry A h) ∂shellLaw) -
      E*p.alpha*shellMoment*(A.card : ℝ) ≤ functional p W σ - freeEnergy p j W := by
  have := shellLaw_probability
  have := THW061.stateValid_positionLaw_probability σ (radius p) univ hσ
  have hpair : Integrable (fun h => expect σ (shellPairs p.geometry A h)) shellLaw :=
    (shellPairs_product_integrable σ hσ A).integral_prod_left
  have hcount : Integrable (fun h => expect σ (shellCount p.geometry A h)) shellLaw :=
    (shellCount_product_integrable σ hσ A).integral_prod_left
  have hmean := shell_linear_average
    (fun h => expect σ (shellPairs p.geometry A h))
    (fun h => expect σ (shellCount p.geometry A h))
    (a*radius p) (a*p.alpha*b⁻¹^3) ((B+C)*p.alpha) (E*p.alpha*(A.card : ℝ))
    (expect σ (localizedClose p.geometry A (scale p b)))
    (functional p W σ - freeEnergy p j W)
    hpair hcount
    (by
      intro h hh
      have hh' := shell_envelope_le hp hB hC hs A hA hv j hj W hW σ hσ hk h hh
      nlinarith only [hh'])
  rw [shellPairs_average σ hσ A] at hmean
  nlinarith only [hmean]

theorem ShellAveragingStatement_holds : SFLean.Full.Contrib.AFD.ShellAveragingStatement := by
  intro a B E C ha hB hE hC
  refine ⟨Real.exp (-8)*a, Real.exp 1*(B+C), E*(shellMoment+1),
    mul_pos (Real.exp_pos _) ha, le_rfl, ?_, ?_, ?_⟩
  · have hexp : 1 ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  · nlinarith [shellMoment_nonneg]
  · intro p b hp hs A hA hv j hj W hW σ hσ hk
    have hav := averaged_envelope hp hB.le hC.le hs A hA hv j hj W hW σ hσ hk
    have hcount := shellCount_average σ hσ A hA
    have hα : 0 < p.alpha := hp.1.2.2.1
    have hr : 0 < radius p := div_pos hα hp.1.2.2.2.2
    have hcoeff : 0 ≤ (B+C)*p.alpha := by positivity
    have hcost := mul_le_mul_of_nonneg_left hcount hcoeff
    have hpair : 0 ≤ expect σ (weightedPairs p.geometry A) :=
      integral_nonneg (weightedPairs_nonneg p.geometry A)
    have hexp : Real.exp (-8) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
    have hpair' := mul_le_mul_of_nonneg_right hexp
      (mul_nonneg (mul_nonneg ha.le hr.le) hpair)
    have herr : E*shellMoment ≤ E*(shellMoment+1) := by nlinarith
    have herr' := mul_le_mul_of_nonneg_right herr
      (mul_nonneg hα.le (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card))
    change Real.exp (-8)*a*radius p*expect σ (weightedPairs p.geometry A) -
      (Real.exp 1*(B+C))*p.alpha*expect σ (weightedCount p.geometry A) +
      (Real.exp (-8)*a)*p.alpha*b⁻¹^3*expect σ (localizedClose p.geometry A (scale p b)) -
      (E*(shellMoment+1))*p.alpha*(A.card : ℝ) ≤ _
    nlinarith only [hav, hcost, hpair', herr']

end SFLean.Full.W.AFD38
