module

public import SFLean.Full.Routes.ProbabilityNodes
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.RTW060

lemma first_mean_geometric_sum (a B M : ℝ) (N : ℕ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hM : 0 ≤ M) (hsmall : a * B < 1) :
    (∑ r ∈ Finset.Icc 1 N, a ^ r * (B ^ (r - 1) * M)) ≤
      a / (1 - a * B) * M := by
  have hid : ∀ k : ℕ,
      (∑ r ∈ Finset.Icc 1 k, a ^ r * (B ^ (r - 1) * M)) =
        a * M * ∑ j ∈ Finset.range k, (a * B) ^ j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
      simp only [Nat.add_sub_cancel, pow_succ, mul_pow]
      ring
  have hq := mul_nonneg ha hB
  have hsum := (summable_geometric_of_lt_one hq hsmall).sum_le_tsum
    (Finset.range N) (fun j _ => pow_nonneg hq j)
  rw [tsum_geometric_of_lt_one hq hsmall] at hsum
  calc
    _ = a * M * ∑ j ∈ Finset.range N, (a * B) ^ j := hid N
    _ ≤ a * M * (1 - a * B)⁻¹ := mul_le_mul_of_nonneg_left hsum (mul_nonneg ha hM)
    _ = a / (1 - a * B) * M := by ring

theorem ExcessSummationStatement_holds :
    SFLean.Full.Routes.ExcessSummationStatement := by
  intro hfirst hchord Ω m μ n F X B θ hadapt hθ hsmall
  obtain ⟨hI, hMom⟩ := hfirst Ω μ n F X B hadapt
  obtain ⟨hprob, hB, _, _, hX, _⟩ := hadapt
  let : IsProbabilityMeasure μ := hprob
  let a : ℝ := Real.exp θ - 1
  have ha : 0 ≤ a := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hθ)
  have hpoint (ω : Ω) :
      Real.exp (θ * ∑ u ∈ Finset.range (n + 1), X u ω) ≤
        1 + ∑ r ∈ Finset.Icc 1 (n + 1), a ^ r *
          ∑ S ∈ (Finset.range (n + 1)).powersetCard r, ∏ u ∈ S, X u ω := by
    exact hchord n (fun u => X u ω) θ hθ (fun u hu => (hX u hu).2 ω)
  have hterms (r : ℕ) : Integrable (fun ω => a ^ r *
      ∑ S ∈ (Finset.range (n + 1)).powersetCard r, ∏ u ∈ S, X u ω) μ :=
    (hI.2 r).const_mul _
  have hseries : Integrable (fun ω =>
      ∑ r ∈ Finset.Icc 1 (n + 1), a ^ r *
        ∑ S ∈ (Finset.range (n + 1)).powersetCard r, ∏ u ∈ S, X u ω) μ :=
    integrable_finsetSum _ (fun r _ => hterms r)
  have hmajor : Integrable (fun ω =>
      1 + ∑ r ∈ Finset.Icc 1 (n + 1), a ^ r *
        ∑ S ∈ (Finset.range (n + 1)).powersetCard r, ∏ u ∈ S, X u ω) μ :=
    (integrable_const (1 : ℝ)).add hseries
  have hexp : Integrable
      (fun ω => Real.exp (θ * ∑ u ∈ Finset.range (n + 1), X u ω)) μ := by
    apply hmajor.mono_nonneg
      ((hI.1.aemeasurable.const_mul θ).exp.aestronglyMeasurable)
    · exact Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le)
    · exact Filter.Eventually.of_forall hpoint
  refine ⟨hI.1, hexp, ?_⟩
  have hintegral := integral_mono hexp hmajor hpoint
  have hmajor_eq :
      (∫ ω, 1 + ∑ r ∈ Finset.Icc 1 (n + 1), a ^ r *
        ∑ S ∈ (Finset.range (n + 1)).powersetCard r, ∏ u ∈ S, X u ω ∂μ) =
      1 + ∑ r ∈ Finset.Icc 1 (n + 1), a ^ r *
        SFLean.Full.Routes.orderedMoment μ n r X := by
    rw [integral_add (integrable_const (1 : ℝ)) hseries,
      integral_finsetSum _ (fun r _ => hterms r)]
    simp only [integral_const, probReal_univ, one_smul,
      integral_const_mul, SFLean.Full.Routes.orderedMoment]
  rw [hmajor_eq] at hintegral
  have hmean : 0 ≤ (∫ ω, ∑ u ∈ Finset.range (n + 1), X u ω ∂μ) := by
    apply integral_nonneg
    intro ω
    exact Finset.sum_nonneg (fun u hu =>
      ((hX u (Nat.le_of_lt_succ (Finset.mem_range.mp hu))).2 ω).1)
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 (n + 1), a ^ r *
        SFLean.Full.Routes.orderedMoment μ n r X := by linarith
    _ ≤ ∑ r ∈ Finset.Icc 1 (n + 1), a ^ r *
        (B ^ (r - 1) * (∫ ω, ∑ u ∈ Finset.range (n + 1), X u ω ∂μ)) := by
      apply Finset.sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_left
        (hMom r (Finset.mem_Icc.mp hr).1) (pow_nonneg ha r)
    _ ≤ _ := first_mean_geometric_sum a B _ (n + 1) ha hB hmean hsmall

end SFLean.Full.W.RTW060
