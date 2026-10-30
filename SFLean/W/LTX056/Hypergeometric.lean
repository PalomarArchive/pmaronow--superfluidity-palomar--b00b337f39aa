module

public import SFLean.Full.Torus.SamplingNodes
public import OAI.Analysis.HardSphere.Conditioning.Sampling

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX056

/-- The number of enumerations of a fixed sample is its size factorial. -/
lemma range_fiber_card (n M : ℕ) (U : Finset (Fin n)) (hU : U.card = M) :
    Nat.card {g : Fin M ↪ Fin n // Finset.univ.map g = U} = M.factorial := by
  let e : {g : Fin M ↪ Fin n // Finset.univ.map g = U} ≃ (Fin M ↪ U) :=
    { toFun := fun g =>
        ⟨fun i => ⟨g.val i, by
          apply Finset.mem_of_subset (Finset.subset_of_eq g.property)
          exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩,
          fun i j h => g.val.injective (congrArg Subtype.val h)⟩
      invFun := fun g => ⟨g.trans (Function.Embedding.subtype _), by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
          exact (g i).property
        · simp [hU]⟩
      left_inv := by intro g; apply Subtype.ext; ext i; rfl
      right_inv := by intro g; ext i; rfl }
  rw [← Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  simp [hU, Nat.descFactorial_eq_factorial_mul_choose]

lemma uniform_range_mass (n M : ℕ) [Nonempty (Fin M ↪ Fin n)]
    (U : Finset (Fin n)) (hU : U.card = M) :
    ((PMF.uniformOfFintype (Fin M ↪ Fin n)).map (fun g => Finset.univ.map g)) U =
      (Nat.choose n M : ℝ≥0∞)⁻¹ := by
  rw [OAI.HardSphere.Sampling.uniform_map_apply, range_fiber_card n M U hU,
    Fintype.card_embedding_eq]
  simp only [Fintype.card_fin]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

lemma uniform_range_law (n M : ℕ) [Nonempty (Fin M ↪ Fin n)]
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))]
    (μ : Measure (Finset (Fin n))) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ U ∂μ, U.card = M)
    (hu : ∀ U : Finset (Fin n), U.card = M →
      μ {U} = (Nat.choose n M : ℝ≥0∞)⁻¹) :
    μ = ((PMF.uniformOfFintype (Fin M ↪ Fin n)).map (fun g => Finset.univ.map g)).toMeasure := by
  apply (PMF.toPMF_eq_iff_toMeasure_eq _ μ).mp
  ext U
  change μ {U} = _
  by_cases hU : U.card = M
  · rw [hu U hU, uniform_range_mass n M U hU]
  · have hz : μ {U} = 0 := measure_mono_null (by
      rintro x (rfl : x = U)
      exact hU) (ae_iff.mp hs)
    rw [hz, OAI.HardSphere.Sampling.uniform_map_apply]
    have : IsEmpty {g : Fin M ↪ Fin n // Finset.univ.map g = U} := ⟨fun g => by
      apply hU
      calc U.card = (Finset.univ.map g.val).card := congrArg Finset.card g.property.symm
           _ = M := by simp⟩
    simp

/-- Expand the test as a sum over sets of unmarked sample positions. -/
lemma exponential_test_expansion (n M : ℕ) (g : Fin M ↪ Fin n) (marks : Finset (Fin n)) :
    ENNReal.ofReal (Real.exp (-Real.log 2 * ((Finset.univ.map g) ∩ marks).card)) =
      (1 / 2 : ℝ≥0∞)^M *
        ∑ S ∈ (Finset.univ : Finset (Fin M)).powerset,
          if (∀ i ∈ S, g i ∉ marks) then (1 : ℝ≥0∞) else 0 := by
  have hhalf : (1 / 2 : ℝ≥0∞) * (1 + 1) = 1 := by
    norm_num only [one_add_one_eq_two, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hprod : ∀ T : Finset (Fin M),
      (1 / 2 : ℝ≥0∞)^(T.filter (fun i => g i ∈ marks)).card =
        (1 / 2 : ℝ≥0∞)^T.card *
          ∏ i ∈ T, (1 + if g i ∉ marks then (1 : ℝ≥0∞) else 0) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      by_cases hm : g a ∈ marks
      · rw [Finset.filter_insert, ite_eq_left hm,
          Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1),
          pow_succ, ih, Finset.card_insert_of_notMem ha, pow_succ,
          Finset.prod_insert ha, ite_eq_right (not_not.mpr hm), add_zero, one_mul]
        ac_rfl
      · rw [Finset.filter_insert, ite_eq_right hm, ih, Finset.card_insert_of_notMem ha,
          Finset.prod_insert ha, pow_succ, ite_eq_left hm]
        calc
          _ = (1 / 2 : ℝ≥0∞)^T.card *
              (((1 / 2 : ℝ≥0∞) * (1 + 1)) *
                ∏ i ∈ T, (1 + if g i ∉ marks then (1 : ℝ≥0∞) else 0)) := by
                  rw [hhalf, one_mul]
          _ = _ := by ac_rfl
  have hcard : ((Finset.univ.map g) ∩ marks).card =
      ((Finset.univ : Finset (Fin M)).filter (fun i => g i ∈ marks)).card := by
    rw [← Finset.card_map g]
    congr 1
    ext x
    simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    aesop
  rw [mul_comm (-Real.log 2), Real.exp_nat_mul, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_pow (by positivity)]
  rw [show ENNReal.ofReal ((2 : ℝ)⁻¹) = (1/2 : ℝ≥0∞) by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
  rw [hcard, hprod]
  simp only [Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases h : ∀ i ∈ S, g i ∉ marks
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro i hi
    simp [h i hi]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi, hm⟩ := h
    apply Finset.prod_eq_zero hi
    simp [hm]

lemma injection_laplace (n M : ℕ) [Nonempty (Fin n)] [Nonempty (Fin M ↪ Fin n)]
    [MeasurableSpace (Fin M ↪ Fin n)] [MeasurableSingletonClass (Fin M ↪ Fin n)]
    (marks : Finset (Fin n)) :
    (∫⁻ g : Fin M ↪ Fin n,
      ENNReal.ofReal (Real.exp (-Real.log 2 * ((Finset.univ.map g) ∩ marks).card))
      ∂(PMF.uniformOfFintype (Fin M ↪ Fin n)).toMeasure) ≤
      ((1 / 2 : ℝ≥0∞) * (1 + ENNReal.ofReal
        ((Nat.card {i : Fin n | i ∉ marks} : ℝ) / n)))^M := by
  let P := PMF.uniformOfFintype (Fin M ↪ Fin n)
  let q := ENNReal.ofReal ((Nat.card {i : Fin n | i ∉ marks} : ℝ) / n)
  have hbad (S : Finset (Fin M)) :
      P.toMeasure {g | ∀ i ∈ S, g i ∉ marks} ≤ q^S.card := by
    rw [PMF.toMeasure_apply_eq_toOuterMeasure]
    simpa only [P, q, Fintype.card_fin, Set.mem_ofPred_eq] using
      OAI.HardSphere.Sampling.uniform_positions_bad (A := Fin M) (V := Fin n)
        {i | i ∉ marks} S
  calc
    _ = (1 / 2 : ℝ≥0∞)^M * ∑ S ∈ (Finset.univ : Finset (Fin M)).powerset,
        P.toMeasure {g | ∀ i ∈ S, g i ∉ marks} := by
      simp_rw [exponential_test_expansion]
      rw [lintegral_const_mul _ (measurable_of_countable _),
        lintegral_finsetSum _ (fun _ _ => measurable_of_countable _)]
      congr 1
      apply Finset.sum_congr rfl
      intro S hS
      simpa only [P, Set.indicator, Set.mem_ofPred_eq, one_mul] using
        (lintegral_indicator_const (μ := P.toMeasure)
          (Set.to_countable {g : Fin M ↪ Fin n | ∀ i ∈ S, g i ∉ marks}).measurableSet 1)
    _ ≤ (1 / 2 : ℝ≥0∞)^M * ∑ S ∈ (Finset.univ : Finset (Fin M)).powerset, q^S.card :=
      mul_le_mul_right (Finset.sum_le_sum (fun S _ => hbad S)) _
    _ = _ := by
      have hsum := Finset.sum_pow_mul_eq_add_pow q 1 (Finset.univ : Finset (Fin M))
      simp only [one_pow, mul_one, Finset.card_univ, Fintype.card_fin] at hsum
      rw [hsum, ← mul_pow, add_comm q]

theorem HypergeometricLaplaceStatement_holds :
    SFLean.Full.Torus.HypergeometricLaplaceStatement := by
  intro n M ms hms μ marks f hμ hMn hf hmarks hs hu
  subst ms
  let : MeasurableSpace (Finset (Fin n)) := ⊤
  let : IsProbabilityMeasure μ := hμ
  by_cases hn : n = 0
  · subst n
    have hM : M = 0 := Nat.eq_zero_of_le_zero hMn
    subst M
    have hm : marks = ∅ := Subsingleton.elim _ _
    simp [hm, hu ∅ (by simp)]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have : Nonempty (Fin M ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hMn)
  let : MeasurableSpace (Fin M ↪ Fin n) := ⊤
  have hB : Nat.card {i : Fin n | i ∉ marks} = n - marks.card := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card {i : Fin n // i ∉ marks} = _
    rw [Fintype.card_subtype_compl]
    simp
  have hcard : marks.card ≤ n := by simpa using marks.card_le_univ
  have hbpos : 0 ≤ (Nat.card {i : Fin n | i ∉ marks} : ℝ) / n :=
    div_nonneg (Nat.cast_nonneg _) hnpos.le
  have hbfrac : (Nat.card {i : Fin n | i ∉ marks} : ℝ) / n ≤ 1 - f := by
    rw [hB, Nat.cast_sub hcard]
    apply (div_le_iff₀ hnpos).mpr
    nlinarith
  have hbase : (1/2 : ℝ≥0∞) * (1 + ENNReal.ofReal
      ((Nat.card {i : Fin n | i ∉ marks} : ℝ) / n)) ≤ ENNReal.ofReal (1-f/2) := by
    have hehalf : (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [hehalf, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) hbpos,
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    linarith
  rw [uniform_range_law n M μ hs hu,
    ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  calc
    _ ≤ ((1/2 : ℝ≥0∞) * (1 + ENNReal.ofReal
        ((Nat.card {i : Fin n | i ∉ marks} : ℝ) / n)))^M := injection_laplace n M marks
    _ ≤ (ENNReal.ofReal (1-f/2))^M := pow_le_pow_left' hbase M
    _ = _ := (ENNReal.ofReal_pow (by linarith [hf.2] : 0 ≤ 1-f/2) M).symm

end SFLean.Full.W.LTX056
