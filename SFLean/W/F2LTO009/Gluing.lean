module

public import SFLean.Full.Fix2.LTOR.SamplingNodes
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology Classical

namespace SFLean.Full.W.F2LTO009
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem measurable_unique_selection {α β : Type*}
    [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace.CountablySeparated α]
    (P : α → β → Prop) (hP : MeasurableSet {z : α × β | P z.1 z.2})
    (hu : ∀ a b c, P a b → P a c → b = c) :
    Measurable (fun a => Classical.epsilon (P a)) := by
  classical
  have hinj : InjOn (Prod.fst : α × β → α) {z | P z.1 z.2} := by
    intro x hx y hy hxy
    apply Prod.ext hxy
    exact hu x.1 x.2 y.2 hx (hxy.symm ▸ hy)
  have hdom : MeasurableSet (Prod.fst '' {z : α × β | P z.1 z.2}) :=
    hP.image_of_measurable_injOn measurable_fst hinj
  intro A hA
  have him : MeasurableSet (Prod.fst ''
      ({z : α × β | P z.1 z.2} ∩ Prod.snd ⁻¹' A)) :=
    (hP.inter (hA.preimage measurable_snd)).image_of_measurable_injOn
      measurable_fst (hinj.mono inter_subset_left)
  have he : (fun a => Classical.epsilon (P a)) ⁻¹' A =
      (Prod.fst '' ({z : α × β | P z.1 z.2} ∩ Prod.snd ⁻¹' A)) ∪
      (if Classical.epsilon (fun _ : β => False) ∈ A then
        (Prod.fst '' {z : α × β | P z.1 z.2})ᶜ else ∅) := by
    ext a
    by_cases ha : ∃ b, P a b
    · have hp := Classical.epsilon_spec ha
      have hd : a ∈ Prod.fst '' {z : α × β | P z.1 z.2} :=
        ⟨(a, Classical.epsilon (P a)), hp, rfl⟩
      have heq : a ∈ Prod.fst '' ({z : α × β | P z.1 z.2} ∩ Prod.snd ⁻¹' A) ↔
          Classical.epsilon (P a) ∈ A := by
        constructor
        · rintro ⟨⟨a', b⟩, ⟨hb, hba⟩, rfl⟩
          exact hu a' b (Classical.epsilon (P a')) hb hp ▸ hba
        · intro h
          exact ⟨(a, Classical.epsilon (P a)), ⟨hp, h⟩, rfl⟩
      by_cases hc : Classical.epsilon (fun _ : β => False) ∈ A <;>
        simp [hc, hd, heq]
    · have hp : P a = fun _ => False := funext fun b => propext
        ⟨fun hb => ha ⟨b, hb⟩, False.elim⟩
      have hd : a ∉ Prod.fst '' {z : α × β | P z.1 z.2} := by
        rintro ⟨⟨a', b⟩, hb, rfl⟩
        exact ha ⟨b, hb⟩
      have hi : a ∉ Prod.fst '' ({z : α × β | P z.1 z.2} ∩ Prod.snd ⁻¹' A) := by
        rintro ⟨z, hz, hza⟩
        exact hd ⟨z, hz.1, hza⟩
      simp [hp, hd, hi]
  rw [he]
  exact him.union (by split <;> simp_all)

theorem measurable_glueTrial (p : SlabParams) :
    Measurable (fun b : C(Time, R3) × C(Time, R3) => glueTrial p b.1 b.2) := by
  apply measurable_unique_selection
  · have hc : IsClosed {z : (C(Time, R3) × C(Time, R3)) × RowPath p |
        ∀ s : Time, z.2 s = if s.val ≤ 1/2 then
          project (side p) (z.1.1 (minusTime s))
        else project (side p) (z.1.2 (plusTime s))} := by
      simp only [Set.ofPred_forall]
      apply isClosed_iInter
      intro s
      split <;> exact isClosed_eq (by fun_prop) (by unfold project; fun_prop)
    exact hc.measurableSet
  · intro b ω η hω hη
    apply ContinuousMap.ext
    intro s
    exact (hω s).trans (hη s).symm

end SFLean.Full.W.F2LTO009
