module

public import SFLean.Full.Routes.RouterNodes
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Data.List.Lex
public import Mathlib.Order.PiLex

@[expose] public section

noncomputable section
open MeasureTheory
open scoped Classical

namespace SFLean.Full.W.RTW084
open SFLean.Full.Routes

def reachSteps {A : Type*} (r : A → A → Prop) : ℕ → A → A → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, reachSteps r n x z ∧ r z y

theorem reflTransGen_iff_steps {A : Type*} (r : A → A → Prop) (x y : A) :
    Relation.ReflTransGen r x y ↔ ∃ n, reachSteps r n x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail y z h hyz ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, y, hn, hyz⟩
  · rintro ⟨n, hn⟩
    induction n generalizing y with
    | zero => exact hn ▸ Relation.ReflTransGen.refl
    | succ n ih =>
      obtain ⟨z, hz, hzy⟩ := hn
      exact (ih z hz).tail hzy

theorem measurable_reflTransGen {Ω A : Type*} [MeasurableSpace Ω] [Countable A]
    (r : Ω → A → A → Prop) (hr : ∀ x y, Measurable fun ω => r ω x y) (x y : A) :
    Measurable fun ω => Relation.ReflTransGen (r ω) x y := by
  have hn : ∀ n x y, Measurable fun ω => reachSteps (r ω) n x y := by
    intro n
    induction n with
    | zero => intro x y; exact measurable_const
    | succ n ih =>
      intro x y
      exact Measurable.exists fun z => (ih x z).and (hr z y)
  simpa only [reflTransGen_iff_steps] using Measurable.exists (fun n => hn n x y)

theorem measurable_component (K r : ℕ) (x : Cell K) :
    Measurable (fun B : Set (Cell K) => component r B x) := by
  apply measurable_set_iff.mpr
  intro y
  exact (measurable_set_mem x).and ((measurable_set_mem y).and
    (measurable_reflTransGen (fun B a b => a ∈ B ∧ b ∈ B ∧ rangeAdj r a b)
      (fun a b => (measurable_set_mem a).and
        ((measurable_set_mem b).and measurable_const)) x y))

theorem measurable_nnReach (x y : Vertex) :
    Measurable (fun B : Set Vertex => nnReach B x y) := by
  exact (measurable_set_mem x).and ((measurable_set_mem y).and
    (measurable_reflTransGen (fun B a b => a ∈ B ∧ b ∈ B ∧ face a b)
      (fun a b => (measurable_set_mem a).and
        ((measurable_set_mem b).and measurable_const)) x y))

theorem measurable_exterior : Measurable exterior := by
  apply measurable_set_iff.mpr
  intro x
  refine (measurable_set_notMem x).and ?_
  apply MeasurableSet.setOfPred_infinite.mem.comp
  apply measurable_set_iff.mpr
  intro y
  exact (measurable_nnReach x y).comp measurable_compl

theorem measurable_fill : Measurable fill :=
  measurable_compl.comp measurable_exterior

theorem measurable_shell : Measurable shell := by
  apply measurable_set_iff.mpr
  intro x
  exact ((measurable_set_mem x).comp measurable_exterior).and
    (Measurable.exists fun y => (measurable_set_mem y).and measurable_const)

theorem measurable_pathIn (a b : Vertex) (W : List Vertex) :
    Measurable (fun C : Set Vertex => pathIn C a b W) := by
  exact measurable_const.and (measurable_const.and (measurable_const.and
    (Measurable.forall fun x => measurable_const.imp (measurable_set_mem x))))

theorem cellLT_trichotomous : Std.Trichotomous (cellLT (K := 0)) := by
  constructor
  intro x y hxy hyx
  change ¬ Pi.Lex (· < ·) (· < ·) (intCoord x) (intCoord y) at hxy
  change ¬ Pi.Lex (· < ·) (· < ·) (intCoord y) (intCoord x) at hyx
  have h := (Pi.trichotomous_lex (β := fun _ : Fin 3 => ℤ)
    (r := ((· < ·) : Fin 3 → Fin 3 → Prop))
    (s := fun {_ : Fin 3} (a b : ℤ) => a < b)).trichotomous
      (intCoord x) (intCoord y) hxy hyx
  have hc : x.coord = y.coord := funext (fun i => congrFun h i)
  cases x
  cases y
  exact congrArg Cell.mk hc

theorem shellPath_unique (C : Set Vertex) (a b : Vertex) (W V : List Vertex)
    (hW : pathIn (shell C) a b W ∧ ∀ W', pathIn (shell C) a b W' →
      W.length ≤ W'.length ∧ (W.length = W'.length → ¬ List.Lex cellLT W' W))
    (hV : pathIn (shell C) a b V ∧ ∀ W', pathIn (shell C) a b W' →
      V.length ≤ W'.length ∧ (V.length = W'.length → ¬ List.Lex cellLT W' V)) : W = V := by
  have hlen := le_antisymm (hW.2 V hV.1).1 (hV.2 W hW.1).1
  exact (@List.Lex.trichotomous Vertex cellLT cellLT_trichotomous).trichotomous W V
    ((hV.2 W hW.1).2 hlen.symm) ((hW.2 V hV.1).2 hlen)

theorem measurable_epsilon_unique {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [Countable A] [Nonempty A] (p : Ω → A → Prop)
    (hp : ∀ a, Measurable fun ω => p ω a)
    (hu : ∀ ω a b, p ω a → p ω b → a = b) :
    Measurable fun ω => Classical.epsilon (p ω) := by
  apply measurable_to_countable'
  intro a
  have heq : (fun ω => Classical.epsilon (p ω) = a) =
      (fun ω => p ω a ∨ (¬ ∃ b, p ω b) ∧ Classical.epsilon (fun _ : A => False) = a) := by
    funext ω
    apply propext
    by_cases h : ∃ b, p ω b
    · have hs := Classical.epsilon_spec h
      simp only [h, not_true, false_and, or_false]
      exact ⟨fun ha => ha ▸ hs, fun ha => hu ω _ _ hs ha⟩
    · have hn : p ω = fun _ => False := by
        funext b
        exact propext ⟨fun hb => h ⟨b, hb⟩, False.elim⟩
      simp [hn]
  change MeasurableSet {ω | Classical.epsilon (p ω) = a}
  rw [heq]
  exact ((hp a).or ((Measurable.exists hp).not.and measurable_const)).setOf

theorem measurable_shellPath [MeasurableSpace (List Vertex)] (a b : Vertex) :
    Measurable (fun C : Set Vertex => shellPath C a b) := by
  apply measurable_epsilon_unique
  · intro W
    exact ((measurable_pathIn a b W).comp measurable_shell).and
      (Measurable.forall fun V => ((measurable_pathIn a b V).comp measurable_shell).imp
        (measurable_const.and (measurable_const.imp measurable_const)))
  · exact fun C W V => shellPath_unique C a b W V

end SFLean.Full.W.RTW084
