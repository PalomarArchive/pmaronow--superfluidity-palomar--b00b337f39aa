module

public import SFLean.Full.Routes.GeometryNodes
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic.Tauto

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW038

open SFLean.Full.Routes

theorem distance_symm {K : ℕ} (x y : Cell K) : Routes.dist x y = Routes.dist y x := by
  unfold Routes.dist
  congr 1
  funext i
  cases K with
  | zero => simp only [coordDist]; omega
  | succ k => simp only [coordDist, Nat.dist_comm]

theorem adjacency_symm {K r : ℕ} {x y : Cell K} (h : rangeAdj r x y) :
    rangeAdj r y x :=
  ⟨h.1.symm, by rw [distance_symm]; exact h.2⟩

theorem insert_excursion {α : Type*} [DecidableEq α] {R : α → α → Prop}
    (W : List α) (a z : α) (ha : a ∈ W) (hW : W.IsChain R)
    (haz : R a z) (hza : R z a) :
    ∃ V : List α, V.IsChain R ∧ V.head? = W.head? ∧
      V.length = W.length + 2 ∧ V.toFinset = insert z W.toFinset := by
  obtain ⟨L, U, rfl⟩ := List.mem_iff_append.mp ha
  obtain ⟨hL, hU⟩ := List.isChain_split.mp hW
  refine ⟨L ++ a :: z :: a :: U, ?_, ?_, ?_, ?_⟩
  · exact List.isChain_split.mpr
      ⟨hL, List.isChain_cons_cons.mpr ⟨haz,
        List.isChain_cons_cons.mpr ⟨hza, hU⟩⟩⟩
  · cases L <;> rfl
  · simp only [List.length_append, List.length_cons]
    omega
  · ext b
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Finset.mem_insert]
    tauto

theorem component_boundary {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (S : Finset (Cell K)) (hx : x ∈ S) (hy : y ∉ S)
    (h : reaches r B x y) :
    ∃ a ∈ S, ∃ z ∈ B, z ∉ S ∧ rangeAdj r a z := by
  have hp := h.2.2
  clear h
  induction hp with
  | refl => exact False.elim (hy hx)
  | @tail v w _ hvw ih =>
      by_cases hv : v ∈ S
      · exact ⟨v, hv, w, hvw.2.1, hy, hvw.2.2⟩
      · exact ih hv

theorem component_trace {K r m : ℕ} (B : Set (Cell K)) (x : Cell K)
    (hx : x ∈ B) (hm : 1 ≤ m) (hsize : atLeast m (component r B x)) :
    ∃ W : List (Cell K), W.head? = some x ∧ W.IsChain (rangeAdj r) ∧
      W.length = 2 * (m - 1) + 1 ∧ W.toFinset.card = m ∧
      ∀ y ∈ W, y ∈ B := by
  obtain ⟨F, hF, hmF⟩ := hsize
  have grow (k : ℕ) (hk : k + 1 ≤ F.card) :
      ∃ W : List (Cell K), W.head? = some x ∧ W.IsChain (rangeAdj r) ∧
        W.length = 2 * k + 1 ∧ W.toFinset.card = k + 1 ∧
        ∀ y ∈ W, y ∈ B := by
    induction k with
    | zero =>
        refine ⟨[x], rfl, List.IsChain.singleton _, by simp, by simp, ?_⟩
        simpa using hx
    | succ k ih =>
        obtain ⟨W, hhead, hchain, hlen, hcard, hB⟩ := ih (by omega)
        obtain ⟨y, hyF, hyW⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show W.toFinset.card < F.card by omega)
        have hxW : x ∈ W.toFinset := List.mem_toFinset.mpr
          (List.mem_of_head? hhead)
        obtain ⟨a, ha, z, hzB, hzW, haz⟩ :=
          component_boundary W.toFinset hxW hyW (hF hyF)
        obtain ⟨V, hV, hVH, hVL, hVF⟩ := insert_excursion W a z
          (List.mem_toFinset.mp ha) hchain haz (adjacency_symm haz)
        refine ⟨V, hVH.trans hhead, hV, by omega, ?_, ?_⟩
        · rw [hVF, Finset.card_insert_of_notMem hzW, hcard]
        · intro b hb
          have hb' : b ∈ insert z W.toFinset := hVF ▸ List.mem_toFinset.mpr hb
          rcases Finset.mem_insert.mp hb' with rfl | hb'
          · exact hzB
          · exact hB b (List.mem_toFinset.mp hb')
  obtain ⟨W, hW⟩ := grow (m - 1) (by omega)
  exact ⟨W, hW.1, hW.2.1, hW.2.2.1, by simpa [Nat.sub_add_cancel hm] using hW.2.2.2.1,
    hW.2.2.2.2⟩

end SFLean.Full.W.RTW038
