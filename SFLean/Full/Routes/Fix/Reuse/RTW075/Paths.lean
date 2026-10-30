module

-- Reused proof work from RTW075.
public import SFLean.Full.Routes.Fix.Reuse.RTW075.Geometry
public import Mathlib.Data.Set.Finite.List

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.Routes.Fix.Reuse.RTW075
open SFLean.Full.Routes

theorem atCell_getElem (W : List Vertex) (i : ℕ) (hi : i < W.length) :
    atCell W i = W[i] := by simp [atCell, List.getElem?_eq_getElem hi]

theorem openWalk_iff_chain (W : List Vertex) : openWalk W ↔ W.IsChain face := by
  rw [List.isChain_iff_getElem]
  constructor <;> intro h i hi
  · simpa only [atCell_getElem W i (by omega), atCell_getElem W (i+1) hi] using h i hi
  · simpa only [atCell_getElem W i (by omega), atCell_getElem W (i+1) hi] using h i hi

theorem path_exists_of_reach {C : Set Vertex} {a b : Vertex} (h : nnReach C a b) :
    ∃ W, pathIn C a b W := by
  obtain ⟨W, hW, hl⟩ := List.exists_isChain_cons_of_relationReflTransGen h.2.2
  refine ⟨a :: W, (openWalk_iff_chain _).mpr (hW.imp (fun _ _ h => h.2.2)), rfl, ?_, ?_⟩
  · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
    exact congrArg some hl
  · intro x hx
    exact hW.induction (fun x => x ∈ C) (a :: W) (fun _ _ h _ => h.2.1)
      (fun _ => h.1) x hx

theorem cellLT_irrefl (x : Vertex) : ¬ cellLT x x := by
  rintro ⟨i, _, hi⟩
  exact lt_irrefl _ hi

theorem cellLT_trans {x y z : Vertex} (hxy : cellLT x y) (hyz : cellLT y z) :
    cellLT x z := by
  obtain ⟨i, hi, hixy⟩ := hxy
  obtain ⟨j, hj, hjyz⟩ := hyz
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨i, fun k hk => (hi k hk).trans (hj k (hk.trans hij)), by rwa [hj i hij] at hixy⟩
  · exact ⟨i, fun k hk => (hi k hk).trans (hj k hk), hixy.trans hjyz⟩
  · exact ⟨j, fun k hk => (hi k (hk.trans hji)).trans (hj k hk), by rwa [hi j hji]⟩

theorem finite_minimum {A : Type*} {r : A → A → Prop}
    (hir : ∀ x, ¬ r x x) (htr : ∀ {x y z}, r x y → r y z → r x z)
    (F : Finset A) (hF : F.Nonempty) : ∃ x ∈ F, ∀ y ∈ F, ¬ r y x := by
  classical
  induction F using Finset.induction_on with
  | empty => exact hF.elim (by simp)
  | @insert a F ha ih =>
    by_cases hne : F.Nonempty
    · obtain ⟨b, hb, hmin⟩ := ih hne
      by_cases hab : r a b
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro c hc hca
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hir _ hca
        · exact hmin c hc (htr hca hab)
      · refine ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
        intro c hc hcb
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hab hcb
        · exact hmin c hc hcb
    · exact ⟨a, Finset.mem_insert_self _ _, by simpa [Finset.not_nonempty_iff_eq_empty.mp hne] using hir a⟩

theorem bounded_lists_finite {C : Set Vertex} (hC : C.Finite) (n : ℕ) :
    {W : List Vertex | cells W ⊆ C ∧ W.length = n}.Finite := by
  let : Fintype C := hC.fintype
  have hf := (List.finite_length_eq C n).image (List.map Subtype.val)
  apply hf.subset
  intro W hW
  refine ⟨W.attachWith (· ∈ C) (fun x hx => hW.1 hx), ?_, ?_⟩
  · simpa using hW.2
  · simp

theorem shellPath_valid {C : Set Vertex} (hC : C.Finite) (hc : connected 1 C)
    {a b : Vertex} (ha : a ∈ shell C) (hb : b ∈ shell C) :
    pathIn (shell C) a b (shellPath C a b) := by
  have hex := path_exists_of_reach (shell_connected hC hc ha hb)
  have hn : ∃ n : ℕ, ∃ W, pathIn (shell C) a b W ∧ W.length = n := by
    obtain ⟨W, hW⟩ := hex
    exact ⟨W.length, W, hW, rfl⟩
  let n := Nat.find hn
  obtain ⟨W, hW, hlen⟩ := Nat.find_spec hn
  let S : Set (List Vertex) := {L | pathIn (shell C) a b L ∧ L.length = n}
  have hS : S.Finite := (bounded_lists_finite (shell_finite hC) n).subset
    (fun L hL => ⟨hL.1.2.2.2, hL.2⟩)
  have hSne : hS.toFinset.Nonempty := ⟨W, hS.mem_toFinset.mpr ⟨hW, hlen⟩⟩
  obtain ⟨L, hL, hmin⟩ := finite_minimum (List.lex_irrefl cellLT_irrefl)
    (fun h₁ h₂ => List.lex_trans cellLT_trans h₁ h₂) hS.toFinset hSne
  have hLS := hS.mem_toFinset.mp hL
  have hex' : ∃ L, pathIn (shell C) a b L ∧
      ∀ W', pathIn (shell C) a b W' → L.length ≤ W'.length ∧
        (L.length = W'.length → ¬ List.Lex cellLT W' L) := by
    refine ⟨L, hLS.1, ?_⟩
    intro W' hW'
    refine ⟨?_, ?_⟩
    · rw [hLS.2]
      exact Nat.find_min' hn ⟨W', hW', rfl⟩
    · intro he
      exact hmin W' (hS.mem_toFinset.mpr ⟨hW', he.symm.trans hLS.2⟩)
  exact (Classical.epsilon_spec hex').1


end SFLean.Full.Routes.Fix.Reuse.RTW075
