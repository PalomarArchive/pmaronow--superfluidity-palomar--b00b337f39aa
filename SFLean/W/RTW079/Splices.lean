module

public import SFLean.W.RTW079.ListOps
public import SFLean.W.RTW079.Budget

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW079

def supported (B : Set Vertex) (P W : List Vertex) : Prop :=
  ∀ z ∈ W, z ∈ P ∨ ∃ C ∈ metComponents B P, z ∈ shell C

theorem splice_preserves (B : Set Vertex) (P W : List Vertex) (a b : Vertex)
    (hfinite : ∀ C ∈ metComponents B P, C.Finite)
    (hends : ∀ C ∈ metComponents B P, a ∈ exterior C ∧ b ∈ exterior C)
    (haB : a ∉ B) (hbB : b ∉ B)
    (hW : W.IsChain face) (hhead : W.head? = some a) (hlast : W.getLast? = some b)
    (hsupport : supported B P W) :
    (spliceStep B W).IsChain face ∧ (spliceStep B W).head? = some a ∧
      (spliceStep B W).getLast? = some b ∧ supported B P (spliceStep B W) := by
  cases hbad : badIndices B W with
  | nil => simpa only [spliceStep, hbad] using ⟨hW, hhead, hlast, hsupport⟩
  | cons k ks =>
    obtain ⟨hk, hkB, hbefore⟩ := bad_first hbad
    have hmem : atCell W k ∈ W := by rw [atCell_eq hk]; exact List.getElem_mem hk
    have hkP : atCell W k ∈ P := by
      rcases hsupport _ hmem with h | ⟨D, hD, hz⟩
      · exact h
      · exact (met_shell_good hD hz hkB).elim
    let C := component 1 B (atCell W k)
    have hC : C ∈ metComponents B P := (met_component_iff B P C).2 ⟨_, hkP, hkB, rfl⟩
    have hkC : atCell W k ∈ C := reaches_refl hkB
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    obtain ⟨hkj, hj, hjC, hafter⟩ := last_visit hk hkC
    change k ≤ j at hkj
    change j < W.length at hj
    change atCell W j ∈ C at hjC
    change ∀ i, j < i → i < W.length → atCell W i ∉ C at hafter
    have hzero : atCell W 0 = a := by
      simp only [atCell, ← List.head?_eq_getElem?, hhead, Option.getD_some]
    have hend : atCell W (W.length-1) = b := by
      simp only [atCell, ← List.getLast?_eq_getElem?, hlast, Option.getD_some]
    have hkpos : 0 < k := by
      by_contra h
      have he : k = 0 := by omega
      exact haB (hzero ▸ (he ▸ hkB))
    have hjlast : j+1 < W.length := by
      by_contra h
      have he : j = W.length-1 := by omega
      exact hbB (hend ▸ (he ▸ component_subset B (atCell W k) hjC))
    have hwalk : openWalk W := (openWalk_iff_chain W).2 hW
    have hleftReach := walk_reach W hwalk Cᶜ 0 (k-1) (by omega) (by omega)
      (fun i _ hi hiC => hbefore i (by omega) (component_subset B (atCell W k) hiC))
    have hrightReach := walk_reach W hwalk Cᶜ (j+1) (W.length-1) (by omega) (by omega)
      (fun i hi _ => hafter i (by omega) (by omega))
    have hleftExt : atCell W (k-1) ∈ exterior C := exterior_of_reach
      (by rw [hzero]; exact (hends C hC).1) hleftReach
    have hrightExt : atCell W (j+1) ∈ exterior C := exterior_of_reach
      (by rw [hend]; exact (hends C hC).2) (nnReach_symm hrightReach)
    have hleftFace : face (atCell W (k-1)) (atCell W k) := by
      have h := hwalk (k-1) (by omega)
      simpa only [Nat.sub_add_cancel hkpos] using h
    have hrightFace : face (atCell W (j+1)) (atCell W j) := face_symm (hwalk j hjlast)
    have hleftShell : atCell W (k-1) ∈ shell C :=
      ⟨hleftExt, atCell W k, hkC, face_dist hleftFace⟩
    have hrightShell : atCell W (j+1) ∈ shell C :=
      ⟨hrightExt, atCell W j, hjC, face_dist hrightFace⟩
    have hpath : pathIn (shell C) (atCell W (k-1)) (atCell W (j+1))
        (shellPath C (atCell W (k-1)) (atCell W (j+1))) := by
      have hf := hfinite C hC
      have hr := shellPath_spec hf.toFinset (by simpa using met_connected hC)
        (by simpa using hleftShell) (by simpa using hrightShell)
      simpa using hr
    have hreplace := replace_arc W (shellPath C (atCell W (k-1)) (atCell W (j+1)))
      (k-1) (j+1) (by omega) hjlast hW ((openWalk_iff_chain _).1 hpath.1) hpath.2.1 hpath.2.2.1
    have he : spliceStep B W = W.take (k-1) ++
        shellPath C (atCell W (k-1)) (atCell W (j+1)) ++ W.drop (j+2) := by
      simp only [spliceStep, hbad, C, j]
    rw [he]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Nat.add_assoc] using hreplace.1
    · simpa only [Nat.add_assoc] using hreplace.2.1.trans hhead
    · simpa only [Nat.add_assoc] using hreplace.2.2.trans hlast
    · intro z hz
      rcases List.mem_append.1 hz with h | h
      · rcases List.mem_append.1 h with hz | hz
        · exact hsupport z (List.mem_of_mem_take hz)
        · exact Or.inr ⟨C, hC, hpath.2.2.2 hz⟩
      · exact hsupport z (List.mem_of_mem_drop h)

theorem detour_supported (B : Set Vertex) (P W : List Vertex) (a b : Vertex)
    (hfinite : ∀ C ∈ metComponents B P, C.Finite)
    (hends : ∀ C ∈ metComponents B P, a ∈ exterior C ∧ b ∈ exterior C)
    (haB : a ∉ B) (hbB : b ∉ B)
    (hW : W.IsChain face) (hhead : W.head? = some a) (hlast : W.getLast? = some b)
    (hsupport : cells W ⊆ cells P) : supported B P (detour B W) := by
  have hall : ∀ t : ℕ, ((spliceStep B)^[t] W).IsChain face ∧
      ((spliceStep B)^[t] W).head? = some a ∧
      ((spliceStep B)^[t] W).getLast? = some b ∧ supported B P ((spliceStep B)^[t] W) := by
    intro t
    induction t with
    | zero => exact ⟨hW, hhead, hlast, fun z hz => Or.inl (hsupport hz)⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact splice_preserves B P _ a b hfinite hends haB hbB ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
  exact (hall W.length).2.2.2

end SFLean.Full.W.RTW079
