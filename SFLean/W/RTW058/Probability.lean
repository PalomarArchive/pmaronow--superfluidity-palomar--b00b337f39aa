module

public import SFLean.W.RTW058.Combinatorics
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

open MeasureTheory
open scoped BigOperators Classical

namespace SFLean.Full.W.RTW058

open SFLean.Full.Routes

variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {F : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} {B : ℝ}

lemma product_bounds (h : adaptedBounds μ n F X B) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (n+1)) (ω : Ω) :
    0 ≤ ∏ u ∈ S, X u ω ∧ (∏ u ∈ S, X u ω) ≤ 1 := by
  rcases h with ⟨_, _, _, _, hX, _⟩
  have hb : ∀ u ∈ S, 0 ≤ X u ω ∧ X u ω ≤ 1 := by
    intro u hu
    exact (hX u (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hS hu)))).2 ω
  exact ⟨Finset.prod_nonneg (fun u hu => (hb u hu).1),
    Finset.prod_le_one₀ (fun u hu => (hb u hu).1) (fun u hu => (hb u hu).2)⟩

lemma product_measurable (h : adaptedBounds μ n F X B) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (n+1)) : Measurable (fun ω => ∏ u ∈ S, X u ω) := by
  rcases h with ⟨_, _, _, hF, hX, _⟩
  apply Finset.measurable_prod
  intro u hu
  have hun : u ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hS hu))
  exact (hX u hun).1.mono (hF u hun) le_rfl

lemma product_measurable_at_sup (h : adaptedBounds μ n F X B) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (n+1)) :
    Measurable[F (S.sup id)] (fun ω => ∏ u ∈ S, X u ω) := by
  rcases h with ⟨_, _, hmono, _, hX, _⟩
  have hsup : S.sup id ≤ n := Finset.sup_le fun u hu =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (hS hu))
  apply Finset.measurable_prod
  intro u hu
  have hus : u ≤ S.sup id := Finset.le_sup (f := id) hu
  exact (hX u (hus.trans hsup)).1.mono (hmono u (S.sup id) hus hsup) le_rfl

lemma product_integrable (h : adaptedBounds μ n F X B) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (n+1)) : Integrable (fun ω => ∏ u ∈ S, X u ω) μ := by
  have : IsProbabilityMeasure μ := h.1
  refine ⟨(product_measurable h S hS).aestronglyMeasurable, .of_bounded (C := 1) ?_⟩
  exact Filter.Eventually.of_forall fun ω =>
    (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (product_bounds h S hS ω).1).le.trans
      (product_bounds h S hS ω).2)

lemma factor_integrable (h : adaptedBounds μ n F X B) (u : ℕ) (hu : u ≤ n) :
    Integrable (X u) μ := by
  simpa using product_integrable h {u}
    (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hu)))

lemma ordered_integrability (h : adaptedBounds μ n F X B) :
    orderedIntegrability μ n X := by
  constructor
  · exact integrable_finsetSum _ fun u hu =>
      factor_integrable h u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))
  · intro r
    exact integrable_finsetSum _ fun S hS =>
      product_integrable h S (Finset.mem_powersetCard.mp hS).1

lemma future_integrable (h : adaptedBounds μ n F X B) (u : ℕ) :
    Integrable (fun ω => ∑ v ∈ Finset.Ioc u n, X v ω) μ := by
  exact integrable_finsetSum _ fun v hv => factor_integrable h v (Finset.mem_Ioc.mp hv).2

lemma product_future_integrable (h : adaptedBounds μ n F X B) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (n+1)) :
    Integrable (fun ω => (∏ u ∈ S, X u ω) *
      ∑ v ∈ Finset.Ioc (S.sup id) n, X v ω) μ := by
  apply (future_integrable h (S.sup id)).bdd_mul
    (product_measurable h S hS).aestronglyMeasurable (c := 1)
  exact Filter.Eventually.of_forall fun ω => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (product_bounds h S hS ω).1]
      using (product_bounds h S hS ω).2

lemma product_future_bound (h : adaptedBounds μ n F X B) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (n+1)) :
    (∫ ω, (∏ u ∈ S, X u ω) * ∑ v ∈ Finset.Ioc (S.sup id) n, X v ω ∂μ) ≤
      B * ∫ ω, ∏ u ∈ S, X u ω ∂μ := by
  have : IsProbabilityMeasure μ := h.1
  have hs : S.sup id ≤ n := Finset.sup_le fun u hu =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (hS hu))
  have hF : F (S.sup id) ≤ m := h.2.2.2.1 _ hs
  have hP := product_integrable h S hS
  have hY := future_integrable h (S.sup id)
  have hPY := product_future_integrable h S hS
  have hce := condExp_mul_of_stronglyMeasurable_left
    (product_measurable_at_sup h S hS).stronglyMeasurable hPY hY
  have hPce := integrable_condExp.congr hce
  calc
    _ = ∫ ω, (∏ u ∈ S, X u ω) *
        condExp (F (S.sup id)) μ (fun z => ∑ v ∈ Finset.Ioc (S.sup id) n, X v z) ω ∂μ := by
      rw [← integral_condExp hF (f := fun ω =>
        (∏ u ∈ S, X u ω) * ∑ v ∈ Finset.Ioc (S.sup id) n, X v ω)]
      exact integral_congr_ae hce
    _ ≤ ∫ ω, (∏ u ∈ S, X u ω) * B ∂μ := by
      apply integral_mono_ae hPce (hP.mul_const B)
      filter_upwards [h.2.2.2.2.2 _ hs] with ω hω
      exact mul_le_mul_of_nonneg_left hω (product_bounds h S hS ω).1
    _ = _ := by rw [integral_mul_const, mul_comm]

lemma ordered_step (h : adaptedBounds μ n F X B) (r : ℕ) (hr : 1 ≤ r) :
    orderedMoment μ n (r+1) X ≤ B * orderedMoment μ n r X := by
  unfold orderedMoment
  calc
    _ = ∫ ω, ∑ S ∈ (Finset.range (n+1)).powersetCard r,
        (∏ u ∈ S, X u ω) * ∑ v ∈ Finset.Ioc (S.sup id) n, X v ω ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => ordered_sum_succ n r hr (fun u => X u ω)
    _ = ∑ S ∈ (Finset.range (n+1)).powersetCard r,
        ∫ ω, (∏ u ∈ S, X u ω) * ∑ v ∈ Finset.Ioc (S.sup id) n, X v ω ∂μ :=
      integral_finsetSum _ fun S hS =>
        product_future_integrable h S (Finset.mem_powersetCard.mp hS).1
    _ ≤ ∑ S ∈ (Finset.range (n+1)).powersetCard r,
        B * ∫ ω, ∏ u ∈ S, X u ω ∂μ := by
      exact Finset.sum_le_sum fun S hS =>
        product_future_bound h S (Finset.mem_powersetCard.mp hS).1
    _ = _ := by
      rw [← Finset.mul_sum, integral_finsetSum _ fun S hS =>
        product_integrable h S (Finset.mem_powersetCard.mp hS).1]

lemma orderedMoment_one (μ : Measure Ω) (n : ℕ) (X : ℕ → Ω → ℝ) :
    orderedMoment μ n 1 X = ∫ ω, ∑ u ∈ Finset.range (n+1), X u ω ∂μ := by
  unfold orderedMoment
  congr 1
  funext ω
  simp [Finset.powersetCard_one]

theorem OrderedMomentStepStatement_holds : SFLean.Full.Routes.OrderedMomentStepStatement := by
  intro Ω m μ n F X B h
  exact ⟨ordered_integrability h, ordered_step h⟩

theorem OrderedFirstMeanStatement_holds : SFLean.Full.Routes.OrderedFirstMeanStatement := by
  intro Ω m μ n F X B h
  refine ⟨ordered_integrability h, ?_⟩
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  clear hr
  induction k with
  | zero => simp [orderedMoment_one]
  | succ k ih =>
    calc
      orderedMoment μ n (k+1+1) X ≤ B * orderedMoment μ n (k+1) X :=
        ordered_step h (k+1) (by omega)
      _ ≤ B * (B^k * (∫ ω, ∑ u ∈ Finset.range (n+1), X u ω ∂μ)) := by
        apply mul_le_mul_of_nonneg_left _ h.2.1
        simpa only [Nat.succ_sub_one] using ih
      _ = _ := by simp [pow_succ, mul_assoc, mul_comm]

end SFLean.Full.W.RTW058
