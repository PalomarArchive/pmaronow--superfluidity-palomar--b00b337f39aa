module

public import SFLean.W.RTW080.RepeatLists

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes
namespace SFLean.Full.W.RTW080

lemma cyclesAux_facts {K : ℕ} (fuel : ℕ) (W : List (Cell K))
    (hchain : W.IsChain face) (hloop : W.head? = W.getLast?) (hlen : W.length ≤ fuel+1) :
    ((cyclesAux fuel W).flatMap edges).Perm (pathEdges W) ∧
      ∀ c ∈ cyclesAux fuel W, closed c ∧ c.Nodup ∧ 2 ≤ c.length ∧ cells c ⊆ cells W := by
  induction fuel generalizing W with
  | zero =>
    have hz := pathEdges_eq_nil_of_short W (by omega)
    simp [cyclesAux, hz]
  | succ fuel ih =>
    cases hrep : repeats W with
    | nil =>
      have hs := loop_nodup_length W hloop (repeats_nil_nodup W hrep)
      have hz := pathEdges_eq_nil_of_short W hs
      simp [cyclesAux, hrep, hz]
    | cons p rest =>
      obtain ⟨i,j⟩ := p
      obtain ⟨hc, hnd, hc₂, hv, hvl, hvlen, hcsub, hvsub, hperm⟩ :=
        repeat_split_facts W i j rest hrep hchain hloop
      obtain ⟨hperm', hcs⟩ := ih (W.take (i+1) ++ W.drop (j+1)) hv hvl (by omega)
      simp only [cyclesAux, hrep, List.flatMap_cons]
      refine ⟨(hperm'.append_left _).trans hperm, ?_⟩
      intro c hmem
      rcases List.mem_cons.mp hmem with he | he
      · subst c
        exact ⟨hc, hnd, hc₂, hcsub⟩
      · obtain ⟨hcc, hcnd, hc₂, hcsub'⟩ := hcs c he
        exact ⟨hcc, hcnd, hc₂, fun z hz => hvsub z (hcsub' hz)⟩

lemma cycles_facts {K : ℕ} (P : List (Cell K)) (hP : closed P) :
    ((cycles P).flatMap edges).Perm (edges P) ∧
      (∀ c ∈ cycles P, closed c ∧ c.Nodup ∧ 2 ≤ c.length ∧ cells c ⊆ cells P) ∧
      ((cycles P).map List.length).sum = P.length := by
  have hchain : (P ++ P.take 1).IsChain face := by
    cases P with
    | nil => simp
    | cons a P => exact (closed_iff_loop a P).mp hP
  have hloop : (P ++ P.take 1).head? = (P ++ P.take 1).getLast? := by
    cases P with
    | nil => rfl
    | cons a P =>
      change some a = ((a :: P) ++ [a]).getLast?
      rw [List.getLast?_append_cons]
      rfl
  have hlen : (P ++ P.take 1).length ≤ P.length+1 := by simp
  obtain ⟨hperm,hcycles⟩ := cyclesAux_facts P.length (P ++ P.take 1) hchain hloop hlen
  have he : pathEdges (P ++ P.take 1) = edges P := by
    cases P with
    | nil => rfl
    | cons a P => exact pathEdges_loop a P
  change ((cycles P).flatMap edges).Perm _ at hperm
  rw [he] at hperm
  refine ⟨hperm, ?_, ?_⟩
  · intro c hc
    obtain ⟨hcc,hnd,h₂,hsub⟩ := hcycles c hc
    refine ⟨hcc,hnd,h₂,?_⟩
    intro z hz
    rcases List.mem_append.mp (hsub hz) with hm | hm
    · exact hm
    · exact List.mem_of_mem_take hm
  · have h := hperm.length_eq
    simpa [List.length_flatMap, Function.comp_def, length_edges] using h

lemma area_cycles (P : List Vertex) (hP : closed P) :
    area P = ((cycles P).map area).sum := by
  have h := (((cycles_facts P hP).1).map (fun e => (intCoord e.1 0 : ℝ) *
    ((intCoord e.2 1 : ℝ) - intCoord e.1 1))).sum_eq
  change ((edges P).map (fun e => (intCoord e.1 0 : ℝ) *
    ((intCoord e.2 1 : ℝ) - intCoord e.1 1))).sum = _
  rw [← h]
  change (((cycles P).flatMap edges).map _).sum = _
  induction cycles P with
  | nil => rfl
  | cons c cs ih => simp [List.flatMap_cons, area, ih]

end SFLean.Full.W.RTW080
