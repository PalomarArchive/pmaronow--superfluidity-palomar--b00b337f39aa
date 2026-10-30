module

public import SFLean.Full.Thermal.Energy.Foundations
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW024

open SFLean.Full.Thermal.Energy

theorem state_weight_le_one {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) (k : ℕ) : σ.weight k ≤ 1 := by
  simpa only [hσ.2.1.tsum_eq] using
    hσ.2.1.summable.le_tsum k (fun i _ => hσ.1 i)

theorem state_entropy_term_nonneg {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) (k : ℕ) :
    0 ≤ -σ.weight k * Real.log (σ.weight k) := by
  exact Real.negMulLog_nonneg (hσ.1 k) (state_weight_le_one hσ k)

theorem state_has_positive_weight {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) : ∃ k, 0 < σ.weight k := by
  by_contra h
  have hz : σ.weight = 0 := by
    funext k
    exact le_antisymm (le_of_not_gt (fun hk => h ⟨k, hk⟩)) (hσ.1 k)
  have hs : (0 : ℝ) = 1 := by simpa only [hz, Pi.zero_apply, tsum_zero] using hσ.2.1.tsum_eq
  exact zero_ne_one hs

theorem state_nonzero_sector {g : Geometry} {j : ℕ} {r : ℝ}
    {σ : State g j} (hσ : stateValid r univ σ) : nonzeroSector g r j := by
  obtain ⟨k, hk⟩ := state_has_positive_weight hσ
  exact ⟨σ.vector k, (hσ.2.2.1 k hk).1, (hσ.2.2.1 k hk).2⟩

theorem state_entropy_hasSum {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) (hS : finiteEntropy σ) :
    HasSum (fun k => Real.negMulLog (σ.weight k)) (entropy σ) := by
  have hn := state_entropy_term_nonneg hσ
  have hs : Summable (fun k => -σ.weight k * Real.log (σ.weight k)) := by
    simpa only [ENNReal.toReal_ofReal (hn _)] using
      ENNReal.summable_toReal (show entropyMass σ ≠ ⊤ from hS)
  have he : entropy σ = ∑' k, -σ.weight k * Real.log (σ.weight k) := by
    simp only [entropy, entropyMass, ← ENNReal.ofReal_tsum_of_nonneg hn hs,
      ENNReal.toReal_ofReal (tsum_nonneg hn)]
  simpa only [Real.negMulLog, he] using hs.hasSum

theorem vacuum_scalar_inner {g : Geometry} (u v : Scalar g 0) :
    inner ℂ u v = inner ℂ (u (default : Config 0)) (v (default : Config 0)) := by
  rw [L2.inner_def]
  have hconst : (fun X : Config 0 => inner ℂ (u X) (v X)) =
      (fun _ : Config 0 => inner ℂ (u default) (v default)) := by
    funext X
    rw [Subsingleton.elim X (default : Config 0)]
  rw [hconst, integral_const]
  simp [Measure.real, configLaw]

theorem vacuum_scalar_value_ne_zero {g : Geometry} (u : Scalar g 0) (h : ‖u‖ = 1) :
    u (default : Config 0) ≠ 0 := by
  intro hz
  have hu : u = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_zero ℂ 2 (configLaw g 0)] with X hX
    rw [hX, Subsingleton.elim X (default : Config 0)]
    exact hz
  have hn : (0 : ℝ) = 1 := by simpa only [hu, norm_zero] using h
  exact zero_ne_one hn

theorem vacuum_positive_index_unique {g : Geometry} {r : ℝ} {O : Set Point}
    {σ : State g 0} (hσ : stateValid r O σ) {k l : ℕ}
    (hk : 0 < σ.weight k) (hl : 0 < σ.weight l) : k = l := by
  by_contra hkl
  have ho := hσ.2.2.2 k l hk hl hkl
  rw [vacuum_scalar_inner, RCLike.inner_apply] at ho
  have hu := vacuum_scalar_value_ne_zero (σ.vector k).1 (hσ.2.2.1 k hk).2
  have hv := vacuum_scalar_value_ne_zero (σ.vector l).1 (hσ.2.2.1 l hl).2
  exact (mul_ne_zero hv (by simpa using hu)) ho

theorem vacuum_weights {g : Geometry} {r : ℝ} {O : Set Point}
    {σ : State g 0} (hσ : stateValid r O σ) :
    ∃ k, σ.weight k = 1 ∧ ∀ l, l ≠ k → σ.weight l = 0 := by
  obtain ⟨k, hk⟩ := state_has_positive_weight hσ
  have hz (l : ℕ) (hl : l ≠ k) : σ.weight l = 0 := by
    apply le_antisymm _ (hσ.1 l)
    exact le_of_not_gt (fun hp => hl (vacuum_positive_index_unique hσ hp hk))
  refine ⟨k, ?_, hz⟩
  rw [← hσ.2.1.tsum_eq, tsum_eq_single k hz]

theorem vacuum_entropy {g : Geometry} {r : ℝ} {O : Set Point}
    {σ : State g 0} (hσ : stateValid r O σ) : entropy σ = 0 := by
  obtain ⟨k, hk, hz⟩ := vacuum_weights hσ
  have he (l : ℕ) : -σ.weight l * Real.log (σ.weight l) = 0 := by
    by_cases hl : l = k
    · simp [hl, hk]
    · simp [hz l hl]
  simp only [entropy, entropyMass, he, ENNReal.ofReal_zero, tsum_zero,
    ENNReal.toReal_zero]

theorem gibbs_variation_vacuum (p : Parameters) (W : Point → ℝ)
    (σ : State p.geometry 0) (hσ : stateValid (radius p) univ σ) :
    freeEnergy p 0 W ≤ functional p W σ := by
  rw [freeEnergy_vacuum]
  simp [functional, stateKinetic, kinetic, expect, particleSum, vacuum_entropy hσ]

end SFLean.Full.W.THW024
