module

public import SFLean.W.AFD33.Counts
public import SFLean.Full.Contrib.AFD3301.InsideLaw
public import SFLean.W.THW063.Count

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD3301
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open Contrib.AFD33 Contrib.AFD3301
open SFLean.Full.W.AFD33

def selectedPairs {J : ℕ} (F : Point × Point → ℝ)
    (A : Finset (Fin J)) (X : Config J) : ℝ :=
  ∑ i ∈ A, ∑ k ∈ A, if i ≠ k then F (X i, X k) else 0

theorem subset_partition_polynomial {ι : Type*} [DecidableEq ι]
    (a b : ι → ℝ) (s : Finset ι) :
    (∑ A ∈ s.powerset, ∏ i ∈ s, if i ∈ A then a i else b i) =
      ∏ i ∈ s, (a i + b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hn (A : Finset ι) (hA : A ∈ s.powerset) : x ∉ A :=
      fun h => hx (Finset.mem_powerset.mp hA h)
    have hp (A : Finset ι) :
        (∏ i ∈ s, if i ∈ insert x A then a i else b i) =
          ∏ i ∈ s, if i ∈ A then a i else b i := by
      apply Finset.prod_congr rfl
      intro i hi
      have hix : i ≠ x := by rintro rfl; exact hx hi
      simp [hix]
    rw [Finset.sum_powerset_insert hx]
    simp_rw [Finset.prod_insert hx]
    simp only [Finset.mem_insert_self, ite_true]
    simp_rw [hp]
    rw [Finset.sum_congr rfl (fun A hA => by rw [ite_eq_right (hn A hA)])]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ih]
    ring

theorem subset_two_label_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (hab : ∀ i, a i + b i = 1) (i k : ι) (hik : i ≠ k) :
    (∑ A ∈ (Finset.univ : Finset ι).powerset,
      if i ∈ A ∧ k ∈ A then THW063.subsetFactor a b A else 0) = a i * a k := by
  let b' : ι → ℝ := fun l => if l = i ∨ l = k then 0 else b l
  have hterm (A : Finset ι) :
      (if i ∈ A ∧ k ∈ A then THW063.subsetFactor a b A else 0) =
        ∏ l, if l ∈ A then a l else b' l := by
    by_cases hA : i ∈ A ∧ k ∈ A
    · rw [ite_eq_left hA]
      apply Finset.prod_congr rfl
      intro l _
      by_cases hl : l ∈ A
      · simp [hl]
      · have hli : l ≠ i := by rintro rfl; exact hl hA.1
        have hlk : l ≠ k := by rintro rfl; exact hl hA.2
        simp [b', hl, hli, hlk]
    · rw [ite_eq_right hA]
      symm
      by_cases hi : i ∈ A
      · apply Finset.prod_eq_zero (Finset.mem_univ k)
        have hk : k ∉ A := fun hk => hA ⟨hi, hk⟩
        simp [hk, b']
      · apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [hi, b']
  simp_rw [hterm]
  rw [subset_partition_polynomial]
  have he (l : ι) : a l + b' l = if l = i ∨ l = k then a l else 1 := by
    by_cases hl : l = i ∨ l = k <;> simp [b', hl, hab l]
  simp_rw [he]
  rw [Finset.prod_ite]
  have hf : Finset.univ.filter (fun l : ι => l = i ∨ l = k) = {i, k} := by
    ext l
    simp
  rw [hf]
  simp [hik]

theorem subset_pair_identity {J : ℕ} (m : Masks)
    (hm : ∀ x, m.inside x ^ 2 + m.outside x ^ 2 = 1)
    (F : Point × Point → ℝ) (X : Config J) :
    (∑ A ∈ (Finset.univ : Finset (Fin J)).powerset,
      THW063.subsetMask m A X * selectedPairs F A X) =
        orderedPairs (insidePairKernel m F) X := by
  have hsel (A : Finset (Fin J)) : selectedPairs F A X =
      ∑ i, ∑ k, if i ∈ A ∧ k ∈ A ∧ i ≠ k then F (X i, X k) else 0 := by
    unfold selectedPairs
    symm
    calc
      _ = ∑ i, if i ∈ A then (∑ k ∈ A, if i ≠ k then F (X i, X k) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ A
        · simp only [hi, true_and, ite_true, ite_and]
          rw [← Finset.sum_filter]
          simp
        · simp [hi]
      _ = _ := by rw [← Finset.sum_filter]; simp
  simp_rw [hsel, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hik : i = k
  · simp [hik]
  · have he := subset_two_label_mass
      (fun l => m.inside (X l)^2) (fun l => m.outside (X l)^2)
      (fun l => hm (X l)) i k hik
    change (∑ A ∈ (Finset.univ : Finset (Fin J)).powerset,
      if i ∈ A ∧ k ∈ A then THW063.subsetMask m A X else 0) = _ at he
    calc
      _ = (∑ A ∈ (Finset.univ : Finset (Fin J)).powerset,
          if i ∈ A ∧ k ∈ A then THW063.subsetMask m A X else 0) * F (X i, X k) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro A _
        by_cases hi : i ∈ A <;> by_cases hk : k ∈ A <;> simp [hi, hk, hik]
      _ = _ := by rw [he]; simp [insidePairKernel, hik]

theorem selectedPairs_map {J : ℕ} (F : Point × Point → ℝ)
    (A : Finset (Fin J)) (π : Equiv.Perm (Fin J)) (X : Config J) :
    selectedPairs F (A.map π.toEmbedding) X = selectedPairs F A (fun i => X (π i)) := by
  simp only [selectedPairs, Finset.sum_map, Equiv.coe_toEmbedding,
    ne_eq, EmbeddingLike.apply_eq_iff_eq]

theorem measurable_selectedPairs {J : ℕ} {F : Point × Point → ℝ}
    (hF : Measurable F) (A : Finset (Fin J)) : Measurable (selectedPairs F A) := by
  unfold selectedPairs
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro k _
  split_ifs
  · exact hF.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
  · exact measurable_const

theorem selectedPairs_bounds {J : ℕ} {F : Point × Point → ℝ}
    (hF : ∀ z, 0 ≤ F z ∧ F z ≤ 1) (A : Finset (Fin J)) (X : Config J) :
    0 ≤ selectedPairs F A X ∧ selectedPairs F A X ≤ (J : ℝ)^2 := by
  have ht (i k : Fin J) :
      0 ≤ (if i ≠ k then F (X i, X k) else 0) ∧
        (if i ≠ k then F (X i, X k) else 0) ≤ 1 := by
    split_ifs
    · exact hF _
    · norm_num
  constructor
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => (ht i k).1
  · calc
      _ ≤ ∑ _i ∈ A, ∑ _k ∈ A, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => (ht i k).2
      _ = (A.card : ℝ)^2 := by simp [sq]
      _ ≤ (J : ℝ)^2 := by
        have hh : (A.card : ℝ) ≤ J := by
          exact_mod_cast (show A.card ≤ J from by simpa using Finset.card_le_univ A)
        nlinarith

theorem integrable_subsetPairs {g : Geometry} {O : Set Point} {J : ℕ} {m : Masks}
    (hm : masksValid g O m) {r : ℝ} {σ : State g J} (hσ : stateValid r univ σ)
    {F : Point × Point → ℝ} (hF : Measurable F) (hb : ∀ z, 0 ≤ F z ∧ F z ≤ 1)
    (A : Finset (Fin J)) :
    Integrable (fun X => THW063.subsetMask m A X * selectedPairs F A X) (positionLaw σ) := by
  have := THW063.positionLaw_probability σ hσ
  apply (integrable_const ((J : ℝ)^2)).mono'
    ((THW063.subsetMask_measurable hm A).mul
      (measurable_selectedPairs hF A)).aestronglyMeasurable
  apply ae_of_all
  intro X
  have ha := THW063.subsetMask_bounds hm A X
  have hp := selectedPairs_bounds hb A X
  change ‖THW063.subsetMask m A X * selectedPairs F A X‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.1 hp.1)]
  calc
    _ ≤ 1 * selectedPairs F A X := mul_le_mul_of_nonneg_right ha.2 hp.1
    _ ≤ _ := by simpa using hp.2

end SFLean.Full.W.AFD3301
