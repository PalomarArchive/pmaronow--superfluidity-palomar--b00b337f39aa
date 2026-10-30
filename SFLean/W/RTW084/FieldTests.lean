module

public import SFLean.W.RTW084.FieldGeometry

@[expose] public section

noncomputable section
open MeasureTheory
open scoped Classical BigOperators

namespace SFLean.Full.W.RTW084
open SFLean.Full.Routes

theorem metComponents_forall {K : ℕ} (B : Set (Cell K)) (P : List (Cell K))
    (q : Set (Cell K) → Prop) :
    (∀ C ∈ metComponents B P, q C) ↔ ∀ a ∈ P, a ∈ B → q (component 1 B a) := by
  simp [metComponents]
  constructor
  · intro h a ha hb
    exact h _ a ha hb rfl
  · intro h C a ha hb heq
    subst C
    exact h a ha hb

theorem measurable_set_eq {Ω A : Type*} [MeasurableSpace Ω] [Countable A]
    {f g : Ω → Set A} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => f ω = g ω := by
  simpa only [Set.ext_iff, Function.comp_apply] using Measurable.forall (fun a =>
    ((measurable_set_mem a).comp hf).iff ((measurable_set_mem a).comp hg))

theorem measurable_met_forall {K : ℕ} (P : List (Cell K))
    (q : Set (Cell K) → Prop) (hq : Measurable q) :
    Measurable fun B : Set (Cell K) => ∀ C ∈ metComponents B P, q C := by
  simp_rw [metComponents_forall]
  exact Measurable.forall fun a => measurable_const.imp
    ((measurable_set_mem a).imp (hq.comp (measurable_component K 1 a)))

theorem measurable_component_in_met (K : ℕ) (a : Cell K) (P : List (Cell K)) :
    Measurable fun B : Set (Cell K) => component 1 B a ∈ metComponents B P := by
  have hm : Measurable fun B : Set (Cell K) =>
      ∃ x, (x ∈ P ∧ x ∈ B) ∧ component 1 B x = component 1 B a :=
    Measurable.exists fun x =>
      ((show Measurable (fun _ : Set (Cell K) => x ∈ P) from measurable_const).and
        (measurable_set_mem x)).and
        (measurable_set_eq (measurable_component K 1 x) (measurable_component K 1 a))
  simpa [metComponents] using hm

theorem metComponents_cons {K : ℕ} (B : Set (Cell K)) (a : Cell K) (P : List (Cell K)) :
    metComponents B (a :: P) =
      if a ∈ B then insert (component 1 B a) (metComponents B P) else metComponents B P := by
  by_cases ha : a ∈ B <;> simp [metComponents, ha]

theorem measurable_met_sum (K : ℕ) (P : List (Cell K)) :
    Measurable fun B : Set (Cell K) => ∑ C ∈ metComponents B P, C.ncard^2 := by
  classical
  induction P with
  | nil => exact measurable_const
  | cons a P ih =>
    have hC : Measurable fun B : Set (Cell K) => (component 1 B a).ncard^2 :=
      (measurable_of_countable fun n : ℕ => n^2).comp
        (measurable_ncard.comp (measurable_component K 1 a))
    have hm := (measurable_set_mem a).and (measurable_component_in_met K a P).not
    have hf : Measurable fun B : Set (Cell K) =>
        if a ∈ B ∧ component 1 B a ∉ metComponents B P then
          (component 1 B a).ncard^2 + ∑ C ∈ metComponents B P, C.ncard^2
        else ∑ C ∈ metComponents B P, C.ncard^2 :=
      Measurable.ite hm.setOf (hC.add ih) ih
    convert hf using 1
    funext B
    by_cases ha : a ∈ B <;>
      by_cases hc : component 1 B a ∈ metComponents B P <;>
        simp [metComponents_cons, ha, hc, Finset.sum_insert, Finset.insert_eq_of_mem]

theorem measurable_budgetOK (n : ℕ) (P : List Vertex) :
    Measurable fun B : Set Vertex => budgetOK n B P := by
  exact (measurable_met_forall P _ MeasurableSet.setOfPred_finite.mem).and
    ((measurable_of_countable fun m : ℕ => m ≤ n).comp (measurable_met_sum 0 P))

theorem measurable_windingSizeOK (K : ℕ) (P : List (Cell K)) :
    Measurable fun B : Set (Cell K) => windingSizeOK K B P := by
  exact measurable_met_forall P _ (MeasurableSet.setOfPred_finite.mem.and
    ((measurable_of_countable fun n : ℕ => n < K/20).comp measurable_ncard))

theorem measurable_image {A D : Type*} [Countable A] (f : A → D) :
    Measurable fun C : Set A => f '' C := by
  apply measurable_set_iff.mpr
  intro d
  exact Measurable.exists fun a => (measurable_set_mem a).and measurable_const

theorem measurable_preimage {A D : Type*} (f : A → D) :
    Measurable fun C : Set D => f ⁻¹' C := by
  apply measurable_set_iff.mpr
  intro a
  exact measurable_set_mem (f a)

theorem measurable_windingFillOK (K : ℕ) (P : List (Cell K)) (a : Vertex) :
    Measurable fun B : Set (Cell K) => windingFillOK K B P a := by
  have hq : Measurable fun C : Set (Cell K) => ∀ y : Vertex, project K y ∈ C →
      project K a ∉ project K '' fill (component 1 (project K ⁻¹' C) y) := by
    exact Measurable.forall fun y => (measurable_set_mem (project K y)).imp
      ((measurable_set_notMem (project K a)).comp
        ((measurable_image (project K)).comp (measurable_fill.comp
          ((measurable_component 0 1 y).comp (measurable_preimage (project K))))))
  convert measurable_met_forall P _ hq using 1
  funext B
  apply propext
  constructor
  · intro h C hC y hy
    exact h C hC _ ⟨y, hy, rfl⟩
  · intro h C hC D ⟨y, hy, hD⟩
    subst D
    exact h C hC y hy

theorem measurable_anchors_test (P : List Vertex) (a : Fin 4 → Vertex) :
    Measurable fun B : Set Vertex => ∀ C ∈ metComponents B P, ∀ b, a b ∉ fill C := by
  exact measurable_met_forall P _ (Measurable.forall fun b =>
    (measurable_set_notMem (a b)).comp measurable_fill)

end SFLean.Full.W.RTW084
