module

public import SFLean.W.RTW074.SpliceWalk

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW074
open SFLean.Full.Routes

theorem accepted_splice_invariant {K : ℕ} (hK : 20 ≤ K) {B : Set (Cell K)}
    {ω : WindingSeed K} (hp : windingPass K B ω) {W : List Vertex} {a b : Vertex}
    (ha0 : a = windingBase K ω 0) (hba : project K b = project K a)
    (hW : openWalk W) (ha : W.head? = some a) (hb : W.getLast? = some b)
    (hs : ∀ z ∈ W, project K z ∈ explored B (winding K ω)) :
    let V := spliceStep (project K ⁻¹' B) W
    openWalk V ∧ V.head? = some a ∧ V.getLast? = some b ∧
      ∀ z ∈ V, project K z ∈ explored B (winding K ω) := by
  dsimp only
  cases hbad : badIndices (project K ⁻¹' B) W with
  | nil => simpa only [spliceStep, hbad] using And.intro hW ⟨ha, hb, hs⟩
  | cons k ks =>
    obtain ⟨hk, hkB, hbefore⟩ := first_bad_spec hbad
    let D := component 1 (project K ⁻¹' B) (atCell W k)
    let C := component 1 B (project K (atCell W k))
    have hxD : atCell W k ∈ D := component_self hkB
    obtain ⟨C', hC', hxC'⟩ := explored_bad_component (hs _ (atCell_mem hk)) hkB
    have hCC : C = C' := component_eq_of_isComponent (met_isComponent hC') hxC'
    have hC : C ∈ metComponents B (winding K ω) := hCC ▸ hC'
    have hD : isComponent 1 (project K ⁻¹' C) D := by
      refine ⟨atCell W k, component_self hkB, ?_⟩
      exact (lifted_component_restrict (by omega : 3 ≤ K) B hkB).symm
    have hfin : D.Finite := accepted_lift_finite hK hp (hs _ (atCell_mem hk)) hkB
    have hconn : connected 1 D := component_connected hkB
    have hfilled : project K a ∉ project K '' fill D := by
      exact ha0 ▸ hp.2 C hC D hD
    have hae : a ∈ exterior D := by
      have hh : a ∉ fill D := fun haf => hfilled ⟨a, haf, rfl⟩
      simpa only [fill, Set.mem_compl_iff, not_not] using hh
    have hbe : b ∈ exterior D := by
      have hh : b ∉ fill D := fun hbf => hfilled ⟨b, hbf, hba⟩
      simpa only [fill, Set.mem_compl_iff, not_not] using hh
    have hkpos : 0 < k := by
      by_contra hn
      have he : k = 0 := by omega
      have hx : atCell W k = a := by rw [he, atCell_head ha]
      exact hae.1 (hx ▸ hxD)
    let L := (List.range W.length).filter fun i => decide (atCell W i ∈ D)
    have hkL : k ∈ L := by
      simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hk, hxD⟩
    let j := L.getLast?.getD k
    have hj := filtered_last_spec W.length (fun i => decide (atCell W i ∈ D)) k hkL
    have hjmem : j < W.length ∧ atCell W j ∈ D := by
      simpa only [L, List.mem_filter, List.mem_range, decide_eq_true_eq] using hj.1
    have hkj : k ≤ j := hj.2 k hkL
    have hjend : j + 1 < W.length := by
      by_contra hn
      have he : j = W.length - 1 := by omega
      have he' : atCell W j = b := by rw [he, atCell_last hb]
      exact hbe.1 (he' ▸ hjmem.2)
    have hafter : ∀ i < W.length, j < i → atCell W i ∉ D := by
      intro i hi hji hiD
      have hiL : i ∈ L := by
        simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hi, hiD⟩
      have hij : i ≤ j := hj.2 i hiL
      omega
    have hprefix : nnReach Dᶜ a (atCell W (k - 1)) := by
      have hh := walk_index_nnReach hW (i := 0) (j := k - 1) (by omega) (by omega)
        (fun t _ ht htD => hbefore t (by omega) (component_subset 1
          (project K ⁻¹' B) (atCell W k) htD))
      simpa only [atCell_head ha] using hh
    have hsuffix : nnReach Dᶜ (atCell W (j + 1)) b := by
      have hh := walk_index_nnReach hW (i := j + 1) (j := W.length - 1)
        (by omega) (by omega) (fun t ht htl => hafter t (by omega) (by omega))
      simpa only [atCell_last hb] using hh
    have hentry : atCell W (k - 1) ∈ shell D := by
      refine ⟨exterior_of_nnReach hae hprefix, atCell W k, hxD, ?_⟩
      apply face_dist
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hW (k - 1) (by omega)
    have hexit : atCell W (j + 1) ∈ shell D :=
      ⟨exterior_of_nnReach hbe (nnReach_symm hsuffix), atCell W j, hjmem.2,
        face_dist (face_symm (hW j hjend))⟩
    let U := shellPath D (atCell W (k - 1)) (atCell W (j + 1))
    have hU : pathIn (shell D) (atCell W (k - 1)) (atCell W (j + 1)) U :=
      shellPath_valid hfin hconn hentry hexit
    let V := W.take (k - 1) ++ U ++ W.drop (j + 2)
    have hV : openWalk V ∧ V.head? = some a ∧ V.getLast? = some b := by
      simpa only [V, Nat.add_assoc] using replace_openWalk hW ha hb
        (by omega : k - 1 < W.length) hjend hU.1 hU.2.1 hU.2.2.1
    simp only [spliceStep, hbad]
    change openWalk V ∧ V.head? = some a ∧ V.getLast? = some b ∧ _
    refine ⟨hV.1, hV.2.1, hV.2.2, ?_⟩
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_append.mp hz with hz | hz
      · exact hs _ (List.mem_of_mem_take hz)
      · exact project_shell_explored (by omega) hC hD ⟨z, hU.2.2.2 hz, rfl⟩
    · exact hs _ (List.mem_of_mem_drop hz)

end SFLean.Full.W.RTW074
