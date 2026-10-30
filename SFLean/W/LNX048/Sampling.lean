module

public import OAI.Analysis.HardSphere.Conditioning.Sampling

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LNX048

theorem count_subsets_bad {A V : Type*} [Fintype A] [Fintype V]
    (B : Set V) (u : A ↪ V) :
    (∑ s : Finset A, if ∀ a ∈ s, u a ∈ B then (1 : ℝ≥0∞) else 0) =
      2^(Finset.univ.filter (fun a => u a ∈ B)).card := by
  let bad := Finset.univ.filter (fun a => u a ∈ B)
  have hsets : (Finset.univ.filter (fun s : Finset A => ∀ a ∈ s, u a ∈ B)) =
      bad.powerset := by
    ext s
    simp [bad, Finset.subset_iff]
  rw [← Finset.sum_filter]
  rw [hsets]
  simp [bad]

theorem uniform_bad_exponential_moment {A V : Type*} [Fintype A] [Fintype V]
    [Nonempty V] [Nonempty (A ↪ V)] (B : Set V) :
    (∑ u : A ↪ V, (PMF.uniformOfFintype (A ↪ V)) u *
      (2 : ℝ≥0∞)^(Finset.univ.filter (fun a => u a ∈ B)).card) ≤
      (1+ENNReal.ofReal ((Nat.card B : ℝ)/(Fintype.card V : ℝ)))^(Fintype.card A) := by
  calc
    _ = ∑ u : A ↪ V, ∑ s : Finset A,
        if ∀ a ∈ s, u a ∈ B then (PMF.uniformOfFintype (A ↪ V)) u else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← count_subsets_bad B u, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      split <;> simp_all
    _ = ∑ s : Finset A, (PMF.uniformOfFintype (A ↪ V)).toOuterMeasure
        {u | ∀ a ∈ s, u a ∈ B} := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [PMF.toOuterMeasure_apply_fintype]
      apply Finset.sum_congr rfl
      intro u _
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    _ ≤ ∑ s : Finset A,
        ENNReal.ofReal ((Nat.card B : ℝ)/(Fintype.card V : ℝ))^s.card :=
      Finset.sum_le_sum fun s _ => OAI.HardSphere.Sampling.uniform_positions_bad B s
    _ = _ := by
      simpa using (Finset.prod_one_add (f := fun _ : A =>
        ENNReal.ofReal ((Nat.card B : ℝ)/(Fintype.card V : ℝ))) Finset.univ).symm

theorem exp_marked_count_identity (good bad M : ℕ) (hcount : good+bad=M) :
    ENNReal.ofReal (Real.exp (-Real.log 2*(good : ℝ))) =
      ENNReal.ofReal ((1/2 : ℝ)^M)*(2 : ℝ≥0∞)^bad := by
  have hr : Real.exp (-Real.log 2*(good : ℝ)) = (1/2 : ℝ)^M*(2 : ℝ)^bad := by
    subst M
    rw [mul_comm (-Real.log 2), Real.exp_nat_mul, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [pow_add, mul_assoc, ← mul_pow]
    norm_num
  rw [hr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem card_outside_marks {V : Type*} [Fintype V] (marks : Finset V) :
    Nat.card {v : V // v ∉ marks} = Fintype.card V-marks.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe]

theorem laplace_of_bad_moment {U : Type*} [Fintype U]
    (P : U → ℝ≥0∞) (good bad : U → ℕ) (M : ℕ) (f : ℝ) (hf : f ≤ 1)
    (hcount : ∀ u, good u+bad u=M)
    (hmoment : (∑ u, P u*(2 : ℝ≥0∞)^(bad u)) ≤ (ENNReal.ofReal (2-f))^M) :
    (∑ u, P u*ENNReal.ofReal (Real.exp (-Real.log 2*(good u : ℝ)))) ≤
      ENNReal.ofReal ((1-f/2)^M) := by
  calc
    _ = ENNReal.ofReal ((1/2 : ℝ)^M)*∑ u, P u*(2 : ℝ≥0∞)^(bad u) := by
      simp_rw [exp_marked_count_identity _ _ _ (hcount _)]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ ENNReal.ofReal ((1/2 : ℝ)^M)*(ENNReal.ofReal (2-f))^M :=
      mul_le_mul_right hmoment _
    _ = _ := by
      rw [← ENNReal.ofReal_pow (by linarith : 0 ≤ 2-f),
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      congr 2
      ring

theorem uniform_marked_laplace {A V : Type*} [Fintype A] [Fintype V]
    [Nonempty V] [Nonempty (A ↪ V)] (marks : Finset V) (f : ℝ)
    (hf : f ∈ Icc (0 : ℝ) 1) (hmarks : f*Fintype.card V ≤ (marks.card : ℝ)) :
    (∑ u : A ↪ V, (PMF.uniformOfFintype (A ↪ V)) u *
      ENNReal.ofReal (Real.exp (-Real.log 2*
        (Finset.univ.filter (fun a => u a ∈ marks)).card))) ≤
      ENNReal.ofReal ((1-f/2)^(Fintype.card A)) := by
  let B : Set V := {v | v ∉ marks}
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hBcard : Nat.card B = Fintype.card V-marks.card := by
    exact card_outside_marks marks
  have hB : (Nat.card B : ℝ)/(Fintype.card V : ℝ) ≤ 1-f := by
    apply (div_le_iff₀ hV).mpr
    rw [hBcard, Nat.cast_sub (Finset.card_le_univ marks)]
    nlinarith
  have hbase : 1+ENNReal.ofReal ((Nat.card B : ℝ)/(Fintype.card V : ℝ)) ≤
      ENNReal.ofReal (2-f) := by
    calc
      _ ≤ 1+ENNReal.ofReal (1-f) := add_le_add_right (ENNReal.ofReal_le_ofReal hB) _
      _ = _ := by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num)
          (by linarith [hf.2])]; congr 1; ring
  apply laplace_of_bad_moment (PMF.uniformOfFintype (A ↪ V))
    (fun u => (Finset.univ.filter (fun a => u a ∈ marks)).card)
    (fun u => (Finset.univ.filter (fun a => u a ∈ B)).card)
    (Fintype.card A) f hf.2
  · intro u
    simpa [B] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset A)) (fun a => u a ∈ marks)
  · simpa only [B, Set.mem_ofPred_eq] using
      (uniform_bad_exponential_moment (A := A) B).trans (pow_le_pow_left' hbase _)

theorem chernoff_constant_bound (f : ℝ) (M : ℕ) (hf : f ∈ Icc (0 : ℝ) 1) :
    Real.exp (Real.log 2*f*M/2)*(1-f/2)^M ≤ Real.exp (-f*M/8) := by
  have hpow : (1-f/2)^M ≤ Real.exp (-(f/2)*(M : ℝ)) := by
    have h := pow_le_pow_left₀ (by linarith [hf.2] : (0 : ℝ) ≤ 1-f/2)
      (show 1-f/2 ≤ Real.exp (-(f/2)) by linarith [Real.add_one_le_exp (-(f/2))]) M
    simpa only [mul_comm (-(f/2)), Real.exp_nat_mul] using h
  calc
    _ ≤ Real.exp (Real.log 2*f*M/2)*Real.exp (-(f/2)*(M : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
    _ = Real.exp (Real.log 2*f*M/2-f*M/2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hlog : Real.log 2 ≤ (3/4 : ℝ) := by linarith [Real.log_two_lt_d9]
      have hprod := mul_le_mul_of_nonneg_right hlog
        (mul_nonneg hf.1 (Nat.cast_nonneg M))
      nlinarith

theorem uniform_marked_chernoff {A V : Type*} [Fintype A] [Fintype V]
    [Nonempty V] [Nonempty (A ↪ V)] (marks : Finset V) (f : ℝ)
    (hf : f ∈ Icc (0 : ℝ) 1) (hmarks : f*Fintype.card V ≤ (marks.card : ℝ)) :
    (PMF.uniformOfFintype (A ↪ V)).toOuterMeasure
      {u | ((Finset.univ.filter (fun a => u a ∈ marks)).card : ℝ) <
        f*Fintype.card A/2} ≤ ENNReal.ofReal (Real.exp (-f*Fintype.card A/8)) := by
  let c := ENNReal.ofReal (Real.exp (Real.log 2*f*Fintype.card A/2))
  calc
    _ ≤ c*∑ u : A ↪ V, (PMF.uniformOfFintype (A ↪ V)) u *
        ENNReal.ofReal (Real.exp (-Real.log 2*
          (Finset.univ.filter (fun a => u a ∈ marks)).card)) := by
      rw [PMF.toOuterMeasure_apply_fintype, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      by_cases hu : ((Finset.univ.filter (fun a => u a ∈ marks)).card : ℝ) <
          f*Fintype.card A/2
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left hu]
        have hweight : 1 ≤ c*ENNReal.ofReal (Real.exp (-Real.log 2*
            (Finset.univ.filter (fun a => u a ∈ marks)).card)) := by
          dsimp only [c]
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          apply ENNReal.one_le_ofReal.mpr
          apply Real.one_le_exp_iff.mpr
          have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have h := mul_nonneg hlog (sub_nonneg.mpr hu.le)
          nlinarith
        calc
          _ = (PMF.uniformOfFintype (A ↪ V)) u*1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_right hweight _
          _ = _ := by ring
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right hu]
        exact zero_le
    _ ≤ c*ENNReal.ofReal ((1-f/2)^(Fintype.card A)) :=
      mul_le_mul_right (uniform_marked_laplace marks f hf hmarks) _
    _ ≤ _ := by
      dsimp only [c]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (chernoff_constant_bound f (Fintype.card A) hf)

end SFLean.Full.W.LNX048
