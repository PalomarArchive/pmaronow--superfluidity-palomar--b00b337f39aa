module

public import SFLean.W.RTW021.FirstRepeat

@[expose] public section

namespace SFLean.Full.W.RTW021

open SFLean.Full.Routes

theorem length_pathEdges {α : Type*} (W : List α) :
    (pathEdges W).length = W.length - 1 := by
  simp only [pathEdges, List.length_zip, List.length_tail]
  omega

theorem pathEdges_nil_of_short {α : Type*} (W : List α) (h : W.length ≤ 1) :
    pathEdges W = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [length_pathEdges]
  omega

theorem cyclesAux_partition {K : ℕ} (n : ℕ) (W : List (Cell K))
    (hl : W.getLast? = W.head?)
    (hf : ∀ e ∈ pathEdges W, face e.1 e.2) (hn : W.length ≤ n+1) :
    ((cyclesAux n W).flatMap edges).Perm (pathEdges W) ∧
    (∀ c ∈ cyclesAux n W, closed c ∧ c.Nodup ∧ 2 ≤ c.length ∧
      ∀ x ∈ c, x ∈ W) := by
  induction n generalizing W with
  | zero =>
    rw [cyclesAux, pathEdges_nil_of_short W hn]
    exact ⟨List.Perm.refl [], by simp⟩
  | succ n ih =>
    cases hr : repeats W with
    | nil =>
      rw [cyclesAux, hr, pathEdges_nil_of_short W (repeats_nil_short W hl hr)]
      exact ⟨List.Perm.refl [], by simp⟩
    | cons p rest =>
      obtain ⟨i,j⟩ := p
      obtain ⟨hc, hd, hlen, hsub, hrl, hrf, hp, he, hne⟩ :=
        repeat_split_properties W i j rest hr hl hf
      let c := (W.drop i).take (j-i)
      let R := W.take (i+1) ++ W.drop (j+1)
      have hfuel : R.length ≤ n+1 := by dsimp [R]; omega
      obtain ⟨hi, hv⟩ := ih R hrl hrf hfuel
      rw [cyclesAux, hr]
      constructor
      · simpa only [List.flatMap_cons] using (hi.append_left (edges c)).trans hp
      · intro d hdmem
        rcases List.mem_cons.mp hdmem with hdc | hdm
        · subst d
          exact ⟨hc, hd, hlen, hsub⟩
        · obtain ⟨h₁, h₂, h₃, h₄⟩ := hv d hdm
          refine ⟨h₁, h₂, h₃, ?_⟩
          intro x hx
          have hxR := h₄ x hx
          rcases List.mem_append.mp hxR with hx | hx
          · exact List.mem_of_mem_take hx
          · exact List.mem_of_mem_drop hx

theorem CycleStepPartitionStatement_holds :
    SFLean.Full.Routes.CycleStepPartitionStatement := by
  intro K P _ hP
  have hf : ∀ e ∈ pathEdges (P ++ P.take 1), face e.1 e.2 := by
    rw [close_edges]
    exact (closed_iff_edges P).mp hP
  have hn : (P ++ P.take 1).length ≤ P.length+1 := by
    simp only [List.length_append, List.length_take]
    omega
  obtain ⟨hp, hv⟩ := cyclesAux_partition P.length (P ++ P.take 1)
    (close_endpoints P) hf hn
  rw [close_edges] at hp
  refine ⟨hp, ?_, ?_⟩
  · intro c hc
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hv c hc
    refine ⟨h₁, h₂, h₃, ?_⟩
    intro x hx
    rcases List.mem_append.mp (h₄ x hx) with hx | hx
    · exact hx
    · exact List.mem_of_mem_take hx
  · have h := hp.length_eq
    simpa only [cycles, List.length_flatMap, length_edges] using h

end SFLean.Full.W.RTW021
