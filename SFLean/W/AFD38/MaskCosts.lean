module

public import SFLean.W.AFD38.Averages

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD38
open Thermal.Energy Thermal.Spatial

theorem shellCount_nonneg {j : ℕ} (g : Geometry) (A : Finset Site)
    (h : ℝ) (X : Config j) : 0 ≤ shellCount g A h X := by
  unfold shellCount particleSum
  apply Finset.sum_nonneg
  intro i hi
  dsimp only
  split_ifs <;> norm_num

theorem shellCount_integrable {g : Geometry} {j : ℕ} (σ : State g j)
    {r : ℝ} (hσ : stateValid r univ σ) (A : Finset Site) (h : ℝ) :
    Integrable (shellCount g A h) (positionLaw σ) := by
  have := THW061.stateValid_positionLaw_probability σ r univ hσ
  unfold shellCount particleSum
  apply integrable_finsetSum Finset.univ
  intro i hi
  exact cutoff_integrable _ _ (measurableSet_lt
    ((THW056.measurable_distanceTo g A).comp (measurable_pi_apply i)) measurable_const)

theorem inside_square_integrable {g : Geometry} {j : ℕ} (σ : State g j)
    {r : ℝ} (hσ : stateValid r univ σ) {O : Set Point} {m : Masks}
    (hm : masksValid g O m) :
    Integrable (particleSum (fun x => m.inside x^2)) (positionLaw σ) := by
  have := THW061.stateValid_positionLaw_probability σ r univ hσ
  obtain ⟨L, hi, ho⟩ := hm.1
  unfold particleSum
  apply integrable_finsetSum Finset.univ
  intro i hi'
  apply (integrable_const (1 : ℝ)).mono'
    ((hi.continuous.measurable.comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro X
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change m.inside (X i)^2 ≤ 1
  have hh := hm.2.2.2.1 (X i)
  nlinarith [sq_nonneg (m.outside (X i))]

theorem shell_inside_le {g : Geometry} {A : Finset Site} {h C : ℝ}
    {O : Set Point} {m : Masks}
    (hm : Fix2.THM1.ShellMaskBoundsStatementV2 g A h C O m) (x : Point) :
    m.inside x^2 ≤ (if distanceTo g A x < h+1 then 1 else 0 : ℝ) := by
  by_cases hh : distanceTo g A x < h+1
  · simp only [ite_eq_left hh]
    have he := hm.2.1.2.2.2.1 x
    nlinarith [sq_nonneg (m.outside x)]
  · rw [ite_eq_right hh, hm.2.2.2.2.1 x (le_of_not_gt hh)]
    norm_num

theorem shell_cost_le {g : Geometry} {A : Finset Site} {h C : ℝ}
    {O : Set Point} {m : Masks} (hC : 0 ≤ C)
    (hm : Fix2.THM1.ShellMaskBoundsStatementV2 g A h C O m) (x : Point) :
    maskCost m x ≤ C * (if distanceTo g A x < h+1 then 1 else 0 : ℝ) := by
  apply (hm.2.2.2.2.2 x).trans
  split_ifs <;> simp_all

theorem shell_mask_expectations {g : Geometry} {j : ℕ} (σ : State g j)
    {r : ℝ} (hσ : stateValid r univ σ) {A : Finset Site} {h C : ℝ}
    {O : Set Point} {m : Masks} (hC : 0 ≤ C)
    (hm : Fix2.THM1.ShellMaskBoundsStatementV2 g A h C O m) :
    expect σ (particleSum (fun x => m.inside x^2)) ≤ expect σ (shellCount g A h) ∧
    expect σ (particleSum (maskCost m)) ≤ C * expect σ (shellCount g A h) := by
  have hi := inside_square_integrable σ hσ hm.2.1
  have hc := THW061.particleSum_maskCost_integrable σ r O m hσ hm.2.1
  have hs := shellCount_integrable σ hσ A h
  constructor
  · apply integral_mono hi hs
    intro X
    exact Finset.sum_le_sum fun i _ => shell_inside_le hm (X i)
  · calc
      _ ≤ ∫ X, C * shellCount g A h X ∂positionLaw σ := by
        apply integral_mono hc (hs.const_mul C)
        intro X
        unfold shellCount particleSum
        dsimp only
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => shell_cost_le hC hm (X i)
      _ = _ := integral_const_mul _ _

theorem shell_cost_absorb {p : Parameters} {j : ℕ} (σ : State p.geometry j)
    (hσ : stateValid (radius p) univ σ) {A : Finset Site} {h B C : ℝ}
    {O : Set Point} {m : Masks} (hα : 1 ≤ p.alpha) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hm : Fix2.THM1.ShellMaskBoundsStatementV2 p.geometry A h C O m) :
    B*p.alpha*expect σ (particleSum (fun x => m.inside x^2)) +
      expect σ (particleSum (maskCost m)) ≤
      (B+C)*p.alpha*expect σ (shellCount p.geometry A h) := by
  have hh := shell_mask_expectations σ hσ hC hm
  have hcount : 0 ≤ expect σ (shellCount p.geometry A h) :=
    integral_nonneg (shellCount_nonneg p.geometry A h)
  have hα0 : 0 ≤ p.alpha := by linarith
  have h1 := mul_le_mul_of_nonneg_left hh.1 (mul_nonneg hB hα0)
  have h2 := mul_le_mul_of_nonneg_right hα (mul_nonneg hC hcount)
  nlinarith

theorem shell_envelope_le {p : Parameters} {b a B E C : ℝ}
    (hp : spatialRegime p b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hs : Fix2.THM1.ShellPenaltyAtStatementV2 p b a B E C)
    (A : Finset Site) (hA : A.Nonempty) (hv : sitesValid p.geometry A)
    (j : ℕ) (hj : j ≤ p.N) (W : Point → ℝ) (hW : smallField W)
    (σ : State p.geometry j) (hσ : stateValid (radius p) univ σ)
    (hk : finiteKinetic σ) (h : ℝ) (hh : 0 ≤ h) :
    a*radius p*expect σ (shellPairs p.geometry A h) +
      a*p.alpha*b⁻¹^3*(if 8 ≤ h then expect σ (localizedClose p.geometry A (scale p b)) else 0) -
      (B+C)*p.alpha*expect σ (shellCount p.geometry A h) -
      E*p.alpha*(h+4)^3*(A.card : ℝ) ≤ functional p W σ - freeEnergy p j W := by
  obtain ⟨O, m, hm, hh'⟩ := hs A hA hv j hj W hW σ hσ hk h hh
  have hc := shell_cost_absorb σ hσ hp.2.1 hB hC hm
  change a*radius p*expect σ (shellPairs p.geometry A h) +
    a*p.alpha*b⁻¹^3*(if 8 ≤ h then expect σ (localizedClose p.geometry A (scale p b)) else 0) -
    B*p.alpha*expect σ (particleSum (fun x => m.inside x^2)) -
    expect σ (particleSum (maskCost m)) - E*p.alpha*(h+4)^3*(A.card : ℝ) ≤ _ at hh'
  linarith

end SFLean.Full.W.AFD38
