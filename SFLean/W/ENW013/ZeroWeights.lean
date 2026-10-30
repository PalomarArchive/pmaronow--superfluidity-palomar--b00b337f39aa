module

public import SFLean.W.ENW013.BlockMixture
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace SFLean.Full.W.ENW013
noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open Matrix SFLean.Full.Entropy Filter

variable {d I : Type*} [Fintype d] [DecidableEq d] [Fintype I] [DecidableEq I]

theorem log_tendsto_posDef {X : Type*} {l : Filter X}
    {M : X → Matrix d d ℂ} {A : Matrix d d ℂ} (hA : A.PosDef)
    (hM : ∀ x, (M x).PosDef) (hc : Tendsto M l (𝓝 A)) :
    Tendsto (fun x => CFC.log (M x)) l (𝓝 (CFC.log A)) := by
  apply (CFC.continuousOn_log.continuousWithinAt ⟨hA.isHermitian, hA.isUnit⟩).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨hc,
    Eventually.of_forall (fun x => ⟨(hM x).isHermitian, (hM x).isUnit⟩)⟩

theorem relative_trace_tendsto {X : Type*} {l : Filter X}
    {M N : X → Matrix d d ℂ} {A B : Matrix d d ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hM : ∀ x, (M x).PosDef)
    (hN : ∀ x, (N x).PosDef) (hcM : Tendsto M l (𝓝 A))
    (hcN : Tendsto N l (𝓝 B)) :
    Tendsto (fun x => (M x * (CFC.log (M x) - CFC.log (N x))).trace.re) l
      (𝓝 ((A * (CFC.log A - CFC.log B)).trace.re)) := by
  have ht : Continuous (fun C : Matrix d d ℂ => C.trace.re) := by fun_prop
  exact ht.continuousAt.tendsto.comp
    (hcM.mul ((log_tendsto_posDef hA hM hcM).sub (log_tendsto_posDef hB hN hcN)))

theorem scalar_log_term_limit {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) :
    Tendsto (fun n : ℕ => (p + 1 / (n + 1 : ℝ)) *
      Real.log ((p + 1 / (n + 1 : ℝ)) / (q + 1 / (n + 1 : ℝ)))) atTop
      (𝓝 (p * Real.log (p / q))) := by
  have he : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hP : Tendsto (fun n : ℕ => p + 1 / (n + 1 : ℝ)) atTop (𝓝 p) := by
    simpa using tendsto_const_nhds.add he
  have hQ : Tendsto (fun n : ℕ => q + 1 / (n + 1 : ℝ)) atTop (𝓝 q) := by
    simpa using tendsto_const_nhds.add he
  by_cases hq0 : q = 0
  · have hp0 : p = 0 := by
      by_contra h
      have := hs (lt_of_le_of_ne hp (Ne.symm h))
      simp [hq0] at this
    have hn (n : ℕ) : (n : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
    simp [hp0, hq0, hn]
  · have hid (x : ℝ) (hx : 0 ≤ x) (y : ℝ) (hy : y ≠ 0) :
        x * Real.log (x / y) = -Real.negMulLog x - x * Real.log y := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · rw [Real.log_div hx0 hy, Real.negMulLog_def]
        ring
    have h := (Real.continuous_negMulLog.continuousAt.tendsto.comp hP).neg.sub
      (hP.mul (hQ.log hq0))
    convert h using 1
    · funext n
      apply hid
      · positivity
      · positivity
    · rw [hid p hp q hq0]

theorem perturbed_mixture_limit (R : I → Matrix d d ℂ) (p : I → ℝ) :
    Tendsto (fun n : ℕ => ∑ i, (p i + 1 / (n + 1 : ℝ)) • R i) atTop
      (𝓝 (∑ i, p i • R i)) := by
  apply tendsto_finsetSum
  intro i _
  have he : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using (tendsto_const_nhds.add he).smul (tendsto_const_nhds (x := R i))

theorem compatible_mixture_dpi [Nonempty I] (R : I → Matrix d d ℂ)
    (hR : ∀ i, (R i).PosDef ∧ (R i).trace.re = 1)
    (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, 0 < p i → 0 < q i)
    (ha : (∑ i, p i • R i).PosDef) (hb : (∑ i, q i • R i).PosDef) :
    ((∑ i, p i • R i) * (CFC.log (∑ i, p i • R i) -
      CFC.log (∑ i, q i • R i))).trace.re ≤ ∑ i, p i * Real.log (p i / q i) := by
  have hpos (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (n : ℕ) (i : I) :
      0 < w i + 1 / (n + 1 : ℝ) := add_pos_of_nonneg_of_pos (hw i) (by positivity)
  have hmat (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
      (∑ i, (w i + 1 / (n + 1 : ℝ)) • R i).PosDef :=
    Matrix.posDef_sum Finset.univ_nonempty (fun i _ => (hR i).1.smul (hpos w hw n i))
  apply le_of_tendsto_of_tendsto
    (relative_trace_tendsto ha hb (hmat p hp) (hmat q hq)
      (perturbed_mixture_limit R p) (perturbed_mixture_limit R q))
    (tendsto_finsetSum _ (fun i _ => scalar_log_term_limit (hp i) (hq i) (hs i)))
  exact Eventually.of_forall (fun n => positive_mixture_dpi R hR
    (fun i => p i + 1 / (n + 1 : ℝ)) (fun i => q i + 1 / (n + 1 : ℝ))
      (hpos p hp n) (hpos q hq n))

theorem ofReal_sum_le_sum (s : Finset I) (f : I → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

theorem classical_log_sum_bound {k : ℕ} (p q : Fin k → ℝ)
    (hpq : CompatibleWeights p q) :
    ENNReal.ofReal (∑ i, p i * Real.log (p i / q i)) ≤ classicalRelative p q := by
  have he : ∑ i, p i * Real.log (p i / q i) =
      ∑ i, (p i * Real.log (p i / q i) + q i - p i) := by
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, hpq.1.2, hpq.2.1.2]
  rw [he]
  apply (ofReal_sum_le_sum _ _).trans_eq
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp0 : p i = 0
  · simp [scalarRelative, hp0]
  · have hq0 : q i ≠ 0 := ne_of_gt (hpq.2.2 i
      (lt_of_le_of_ne (hpq.1.1 i) (Ne.symm hp0)))
    simp [scalarRelative, hp0, hq0]

end
end SFLean.Full.W.ENW013
