module

public import SFLean.Full.Routes.Core
public import Mathlib.Data.List.Chain

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW082
open SFLean.Full.Routes

variable {α : Type*}

theorem trace_insert_excursion (R : α → α → Prop) (hR : ∀ ⦃a b⦄, R a b → R b a)
    (W : List α) (hW : W.IsChain R) (u v : α) (hu : u ∈ W) (huv : R u v) :
    ∃ W' : List α, W'.IsChain R ∧ W'.head? = W.head? ∧
      W'.length = W.length+2 ∧ ∀ a, a ∈ W' ↔ a = v ∨ a ∈ W := by
  obtain ⟨L, T, rfl⟩ := List.mem_iff_append.mp hu
  refine ⟨L ++ u :: v :: u :: T, ?_, ?_, ?_, ?_⟩
  · rw [List.isChain_split] at hW ⊢
    exact ⟨hW.1, List.isChain_cons_cons.mpr ⟨huv,
      List.isChain_cons_cons.mpr ⟨hR huv, hW.2⟩⟩⟩
  · cases L <;> rfl
  · simp
    omega
  · intro a
    simp only [List.mem_append, List.mem_cons]
    tauto

theorem reach_boundary (R : α → α → Prop) (S : Set α) {x y : α}
    (h : Relation.ReflTransGen R x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, R u v := by
  induction h with
  | refl => exact (hy hx).elim
  | @tail y z hxy hyz ih =>
    by_cases hys : y ∈ S
    · exact ⟨y, hys, z, hy, hyz⟩
    · exact ih hys

theorem finite_trace {R : α → α → Prop} (hR : ∀ ⦃a b⦄, R a b → R b a) (A : Set α)
    (hA : ∀ a b, R a b → b ∈ A) (x : α) (hx : x ∈ A)
    (hreach : ∀ y ∈ A, Relation.ReflTransGen R x y)
    (F : Finset α) (hF : (F : Set α) ⊆ A) (m : ℕ) (hm : 1 ≤ m) (hmF : m ≤ F.card) :
    ∃ W : List α, W.IsChain R ∧ W.head? = some x ∧
      W.length = 2*(m-1)+1 ∧ W.toFinset.card = m ∧ ∀ a ∈ W, a ∈ A := by
  have hgrow : ∀ n : ℕ, n < m → ∃ W : List α,
      W.IsChain R ∧ W.head? = some x ∧ W.length = 2*n+1 ∧
      W.toFinset.card = n+1 ∧ ∀ a ∈ W, a ∈ A := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨[x], .singleton _, rfl, rfl, by simp, ?_⟩
      simpa using hx
    | succ n ih =>
      obtain ⟨W, hW, hhead, hlen, hcard, hsub⟩ := ih (by omega)
      have hnot : ¬ F ⊆ W.toFinset := by
        intro h
        have := Finset.card_le_card h
        omega
      obtain ⟨y, hyF, hyW⟩ := Finset.not_subset.mp hnot
      obtain ⟨u, hu, v, hv, huv⟩ := reach_boundary R (W.toFinset : Set α)
        (hreach y (hF hyF)) (by simpa using List.mem_of_head? hhead) (by simpa using hyW)
      obtain ⟨W', hc, hh, hl, hs⟩ := trace_insert_excursion R hR W hW u v
        (by simpa using hu) huv
      refine ⟨W', hc, hh.trans hhead, by omega, ?_, ?_⟩
      · have heq : W'.toFinset = insert v W.toFinset := by
          ext a
          simpa using hs a
        rw [heq, Finset.card_insert_of_notMem (by simpa using hv), hcard]
      · intro a ha
        rcases (hs a).mp ha with rfl | ha
        · exact hA _ _ huv
        · exact hsub a ha
  obtain ⟨W, hc, hh, hl, hs, ha⟩ := hgrow (m-1) (by omega)
  exact ⟨W, hc, hh, hl, by simpa [Nat.sub_add_cancel hm] using hs, ha⟩

end SFLean.Full.W.RTW082
