module

public import SFLean.W.AFD37.StateBounds

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD37
open Thermal.Energy Thermal.Spatial

def shellA : ℝ := min cubeConstant nearConstant / 3

theorem shellA_pos : 0 < shellA := by
  unfold shellA cubeConstant nearConstant
  positivity

theorem inside_kinetic (p : Parameters) (b : ℝ) (hp : spatialRegime p b)
    (hcell : CellEnergyStatement) (hnear : NearEnergyStatement)
    {j : ℕ} {O : Set Point} {σ : State p.geometry j}
    (hσ : stateValid (radius p) O σ) (hk : finiteKinetic σ) :
    shellA * radius p * expect σ (pairCount p.geometry Finset.univ) +
      shellA * p.alpha * b⁻¹^3 *
        expect σ (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ)) ≤
      (2/3 : ℝ) * stateKinetic σ := by
  have hr : 0 < radius p := div_pos hp.1.2.2.1 hp.1.2.2.2.2
  have hb : 0 < b := hp.2.2.2.2.1
  have hscale : radius p < scale p b := hp.2.2.2.2.2.2.1
  have hs : scale p b < 1 := lt_trans hp.2.2.2.2.2.2.2 (by norm_num)
  have h1 := cell_state_bound hcell hp.1.1 hr hσ hk
  have h2 := near_state_bound hnear hp.1.1 hr hscale hs hσ hk
  have hc : 3*shellA ≤ cubeConstant := by
    dsimp [shellA]
    linarith only [min_le_left cubeConstant nearConstant]
  have hn : 3*shellA ≤ nearConstant := by
    dsimp [shellA]
    linarith only [min_le_right cubeConstant nearConstant]
  have hP : 0 ≤ expect σ (pairCount p.geometry Finset.univ) :=
    integral_nonneg (THW045.pairCount_nonneg _ _)
  have hN : 0 ≤ expect σ (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ)) :=
    integral_nonneg fun _ => Nat.cast_nonneg _
  have hid : nearConstant * radius p / (scale p b)^3 = nearConstant * p.alpha * b⁻¹^3 := by
    rw [mul_div_assoc, scale_coefficient p b hp.1.2.2.2.2]
    ring
  rw [hid] at h2
  have h1' := mul_le_mul_of_nonneg_right hc (mul_nonneg hr.le hP)
  have h2' := mul_le_mul_of_nonneg_right hn
    (mul_nonneg (mul_nonneg hp.1.2.2.1.le (by positivity : 0 ≤ b⁻¹^3)) hN)
  nlinarith only [h1, h2, h1', h2']

theorem inside_functional (p : Parameters) (b C : ℝ) (hp : spatialRegime p b)
    (he : KineticEntropyStatement (1/3) C)
    (hcell : CellEnergyStatement) (hnear : NearEnergyStatement)
    {j : ℕ} {O : Set Point} (hO : IsOpen O) {σ : State p.geometry j}
    (hσ : stateValid (radius p) O σ) (hk : finiteKinetic σ)
    {W : Point → ℝ} (hW : smallField W) :
    shellA * radius p * expect σ (pairCount p.geometry Finset.univ) +
      shellA * p.alpha * b⁻¹^3 *
        expect σ (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ)) -
      (p.T+1)*(j : ℝ) - C*p.T*regionSize p.geometry O *
        (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)) ≤ functional p W σ := by
  have hkin := inside_kinetic p b hp hcell hnear hσ hk
  have hent := (he (by norm_num) p.geometry hp.1.1 (radius p) j O σ hO
    (region_finite p.geometry hp.1.1 O) hσ hk p.T hp.1.2.2.2.1).2
  have hfield := (smallField_expect hσ hW).2
  dsimp only [functional]
  linarith only [hkin, hent, hfield]

end SFLean.Full.W.AFD37
