module

-- Reused proof work from RTW083.
public import SFLean.Full.Routes.RouterNodes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW083

open SFLean.Full.Routes

def steps {K : ℕ} (r : ℕ) (B : Set (Cell K)) : ℕ → Cell K → Cell K → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, steps r B n x z ∧ z ∈ B ∧ y ∈ B ∧ rangeAdj r z y

theorem steps_iff {K : ℕ} (r : ℕ) (B : Set (Cell K)) (x y : Cell K) :
    (∃ n, steps r B n x y) ↔
      Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ rangeAdj r a b) x y := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing y with
    | zero => exact hn ▸ Relation.ReflTransGen.refl
    | succ n ih =>
      obtain ⟨z, hz, he⟩ := hn
      exact (ih z hz).tail he
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail y z h he ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, y, hn, he⟩

theorem measurable_field_eval {K : ℕ} (x : Cell K) :
    MeasurableSet {B : Cell K → Bool | B x = true} := by
  exact measurableSet_eq_fun (measurable_pi_apply x) measurable_const

theorem measurable_steps {K : ℕ} (r n : ℕ) (x y : Cell K) :
    MeasurableSet {B : Cell K → Bool | steps r {z | B z = true} n x y} := by
  induction n generalizing x y with
  | zero => exact MeasurableSet.const _
  | succ n ih =>
    change MeasurableSet {B : Cell K → Bool | ∃ z,
      steps r {a | B a = true} n x z ∧ B z = true ∧ B y = true ∧ rangeAdj r z y}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun z =>
      (ih x z).inter ((measurable_field_eval z).inter
        ((measurable_field_eval y).inter (MeasurableSet.const (rangeAdj r z y))))

theorem measurable_component_mem {K : ℕ} (r : ℕ) (x y : Cell K) :
    MeasurableSet {B : Cell K → Bool | y ∈ component r {z | B z = true} x} := by
  have hm : MeasurableSet {B : Cell K → Bool | ∃ n, steps r {z | B z = true} n x y} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurable_steps r n x y
  convert (measurable_field_eval x).inter ((measurable_field_eval y).inter hm) using 1
  ext B
  exact and_congr_right fun _ => and_congr_right fun _ => (steps_iff r _ x y).symm

theorem measurable_component_eq {K : ℕ} (r : ℕ) (x : Cell K) (F : Finset (Cell K)) :
    MeasurableSet {B : Cell K → Bool | component r {z | B z = true} x = F} := by
  have he : {B : Cell K → Bool | component r {z | B z = true} x = F} =
      {B | ∀ y, y ∈ component r {z | B z = true} x ↔ y ∈ F} := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.ext_iff, Finset.mem_coe]
  rw [he]
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun y =>
    (measurable_component_mem r x y).iff (MeasurableSet.const (y ∈ F))

theorem measurable_component_finite {K : ℕ} (r : ℕ) (x : Cell K) :
    MeasurableSet {B : Cell K → Bool | (component r {z | B z = true} x).Finite} := by
  have he : {B : Cell K → Bool | (component r {z | B z = true} x).Finite} =
      {B | ∃ F : Finset (Cell K), component r {z | B z = true} x = F} := by
    ext B
    change (component r {z | B z = true} x).Finite ↔ _
    exact ⟨fun h => ⟨h.toFinset, h.coe_toFinset.symm⟩,
      fun ⟨F, hF⟩ => hF ▸ F.finite_toSet⟩
  rw [he]
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun F => measurable_component_eq r x F

theorem measurable_component_ncard {K : ℕ} (r : ℕ) (x : Cell K) :
    Measurable (fun B : Cell K → Bool => (component r {z | B z = true} x).ncard) := by
  apply measurable_to_countable'
  intro n
  have he : {B : Cell K → Bool | (component r {z | B z = true} x).ncard = n} =
      {B | (∃ F : Finset (Cell K), component r {z | B z = true} x = F ∧ F.card = n) ∨
        (n = 0 ∧ (component r {z | B z = true} x).Infinite)} := by
    ext B
    change _ = n ↔ _
    constructor
    · intro h
      by_cases hf : (component r {z | B z = true} x).Finite
      · exact Or.inl ⟨hf.toFinset, hf.coe_toFinset.symm, by
          rwa [← Set.ncard_eq_toFinset_card _ hf]⟩
      · exact Or.inr ⟨by simpa [Set.ncard, Set.Infinite.encard_eq hf] using h.symm, hf⟩
    · rintro (⟨F, hF, hn⟩ | ⟨rfl, hi⟩)
      · rw [hF, Set.ncard_coe_finset, hn]
      · simp [Set.ncard, hi.encard_eq]
  change MeasurableSet {B : Cell K → Bool | (component r {z | B z = true} x).ncard = n}
  rw [he]
  apply MeasurableSet.union
  · change MeasurableSet {B : Cell K → Bool | ∃ F : Finset (Cell K),
      component r {z | B z = true} x = F ∧ F.card = n}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun F =>
      (measurable_component_eq r x F).inter (MeasurableSet.const (F.card = n))
  · exact (MeasurableSet.const (n = 0)).inter (measurable_component_finite r x).compl

theorem measurable_component_square {K : ℕ} (x : Cell K) :
    Measurable (fun B : Cell K → Bool =>
      ENNReal.ofReal (((component 1 {z | B z = true} x).ncard : ℝ)^2)) := by
  exact (measurable_of_countable (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^2))).comp
    (measurable_component_ncard 1 x)

theorem component_empty_of_not_mem {K : ℕ} (r : ℕ) (B : Set (Cell K))
    (x : Cell K) (hx : x ∉ B) : component r B x = ∅ := by
  ext y
  exact ⟨fun h => hx h.1, False.elim⟩

theorem metComponents_cons (B : Set Vertex) (x : Vertex) (P : List Vertex) :
    metComponents B (x :: P) =
      if x ∈ B then insert (component 1 B x) (metComponents B P) else metComponents B P := by
  by_cases hx : x ∈ B <;> simp [metComponents, hx]

theorem budget_sum_le_occurrences (B : Set Vertex) (P : List Vertex) :
    (∑ C ∈ metComponents B P, C.ncard^2) ≤
      (P.map fun z => (component 1 B z).ncard^2).sum := by
  induction P with
  | nil => simp [metComponents]
  | cons x P ih =>
    simp only [metComponents_cons, List.map_cons, List.sum_cons]
    by_cases hx : x ∈ B
    · rw [ite_eq_left hx]
      by_cases hm : component 1 B x ∈ metComponents B P
      · rw [Finset.insert_eq_of_mem hm]
        exact ih.trans (Nat.le_add_left _ _)
      · rw [Finset.sum_insert hm]
        exact Nat.add_le_add_left ih _
    · rw [ite_eq_right hx]
      exact ih.trans (Nat.le_add_left _ _)

end SFLean.Full.Routes.Fix.Reuse.RTW083
