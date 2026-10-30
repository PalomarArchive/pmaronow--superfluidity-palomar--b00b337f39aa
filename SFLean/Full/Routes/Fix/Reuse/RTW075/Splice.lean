module

-- Reused proof work from RTW075.
public import SFLean.Full.Routes.Fix.Reuse.RTW075.Indices

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.Routes.Fix.Reuse.RTW075
open SFLean.Full.Routes

theorem spliceStep_progress {B : Set Vertex} {P W : List Vertex} {a b : Vertex}
    (hW : pathIn Set.univ a b W)
    (horigin : ∀ z ∈ W, z ∈ B → z ∈ P)
    (hcomponents : ∀ z ∈ P, z ∈ B → (component 1 B z).Finite ∧
      a ∈ exterior (component 1 B z) ∧ b ∈ exterior (component 1 B z))
    (ha : a ∉ B) (hb : b ∉ B) {k : ℕ} {ks : List ℕ}
    (hbad : badIndices B W = k :: ks) :
    pathIn Set.univ a b (spliceStep B W) ∧
    (∀ z ∈ spliceStep B W, z ∈ B → z ∈ P) ∧
      badCount B (spliceStep B W) < badCount B W := by
  obtain ⟨hkW, hkB, hfirst⟩ := bad_first hbad
  let C := component 1 B (atCell W k)
  let j := lastComponentIndex B W k
  obtain ⟨hkj, hjW, hjC, hlast⟩ := last_component_index hkW hkB
  have hk : 1 ≤ k := by
    by_contra hn
    have he : k = 0 := by omega
    rw [he, atCell_head hW.2.1] at hkB
    exact ha hkB
  have hj : j+1 < W.length := by
    by_contra hn
    have he : j = W.length-1 := by dsimp [j]; omega
    have hjB : atCell W j ∈ B := component_subset hjC
    rw [he, atCell_last hW.2.2.1] at hjB
    exact hb hjB
  obtain ⟨hCfin, haC, hbC⟩ := hcomponents _ (horigin _ (atCell_mem hkW) hkB) hkB
  have hpre : cells (W.take (k-1)) ⊆ Bᶜ := by
    intro z hz hzB
    obtain ⟨i, hi, he⟩ := List.mem_take_iff_getElem.mp hz
    have hiW : i < W.length := by omega
    have hiz : atCell W i = z := (atCell_getElem W i hiW).trans he
    exact hfirst i (by omega) (hiz.symm ▸ hzB)
  have hp : nnReach Cᶜ a (atCell W (k-1)) := by
    have h := walk_reach_interval hW.1 0 (k-1) (by omega) (by omega)
      (fun i _ hi => (show atCell W i ∈ Cᶜ from
        fun hiC => hfirst i (by omega) (component_subset hiC)))
    rwa [atCell_head hW.2.1] at h
  have hs : nnReach Cᶜ b (atCell W (j+1)) := by
    have h := walk_reach_interval hW.1 (j+1) (W.length-1) (by omega) (by omega)
      (fun i hi hiW => (show atCell W i ∈ Cᶜ from
        hlast i (by omega) (by omega)))
    rw [atCell_last hW.2.2.1] at h
    exact nnReach_symm h
  have hentry : atCell W (k-1) ∈ shell C := by
    refine ⟨exterior_of_chain hCfin haC hp, atCell W k, component_mem_self hkB, ?_⟩
    have hf := hW.1 (k-1) (by omega)
    have he : k-1+1 = k := by omega
    rw [he] at hf
    exact face_dist_one hf
  have hexit : atCell W (j+1) ∈ shell C := by
    refine ⟨exterior_of_chain hCfin hbC hs, atCell W j, hjC, ?_⟩
    apply face_dist_one
    apply (face_dictionary _ _).mpr
    exact OAI.HardSphere.Lattice.nearestStep_symm ((face_dictionary _ _).mp (hW.1 j hj))
  let R := shellPath C (atCell W (k-1)) (atCell W (j+1))
  have hR : pathIn (shell C) (atCell W (k-1)) (atCell W (j+1)) R :=
    shellPath_valid hCfin (component_connected hkB) hentry hexit
  have hRgood : cells R ⊆ Bᶜ := fun _ hz => shell_good hkB (hR.2.2.2 hz)
  have hRpath : pathIn Set.univ (atCell W (k-1)) (atCell W (j+1)) R :=
    ⟨hR.1, hR.2.1, hR.2.2.1, Set.subset_univ _⟩
  have hstep : spliceStep B W = W.take (k-1) ++ R ++ W.drop (j+2) := by
    simp only [spliceStep, hbad]
    rfl
  rw [hstep]
  refine ⟨replacement_path hW hk hkj hj hRpath, ?_,
    replacement_badCount hkW hkj hkB hpre hRgood⟩
  intro z hz hzB
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · exact horigin z (List.mem_of_mem_take hz) hzB
    · exact (hRgood hz hzB).elim
  · exact horigin z (List.mem_of_mem_drop hz) hzB

theorem detour_fuel {B : Set Vertex} {P : List Vertex} {a b : Vertex}
    (hcomponents : ∀ z ∈ P, z ∈ B → (component 1 B z).Finite ∧
      a ∈ exterior (component 1 B z) ∧ b ∈ exterior (component 1 B z))
    (ha : a ∉ B) (hb : b ∉ B) (n : ℕ) (W : List Vertex)
    (hW : pathIn Set.univ a b W) (horigin : ∀ z ∈ W, z ∈ B → z ∈ P)
    (hcount : badCount B W ≤ n) :
    pathIn Bᶜ a b ((spliceStep B)^[n] W) := by
  induction n generalizing W with
  | zero =>
    change pathIn Bᶜ a b W
    exact ⟨hW.1, hW.2.1, hW.2.2.1, (badCount_zero_iff).mp (by omega)⟩
  | succ n ih =>
    cases hbad : badIndices B W with
    | nil =>
      have hfix : spliceStep B W = W := by simp only [spliceStep, hbad]
      rw [Function.iterate_fixed hfix]
      exact ⟨hW.1, hW.2.1, hW.2.2.1, badIndices_nil_iff.mp hbad⟩
    | cons k ks =>
      obtain ⟨hpath, hor, hdec⟩ := spliceStep_progress hW horigin hcomponents ha hb hbad
      rw [Function.iterate_succ_apply]
      exact ih _ hpath hor (by omega)

theorem detour_path {B : Set Vertex} {P : List Vertex} {a b : Vertex}
    (hP : pathIn Set.univ a b P)
    (hcomponents : ∀ z ∈ P, z ∈ B → (component 1 B z).Finite ∧
      a ∈ exterior (component 1 B z) ∧ b ∈ exterior (component 1 B z))
    (ha : a ∉ B) (hb : b ∉ B) : pathIn Bᶜ a b (detour B P) := by
  exact detour_fuel hcomponents ha hb P.length P hP (fun _ hz _ => hz)
    (List.length_filter_le _ _)

theorem anchor_good {H : ℕ} {x : Vertex} {B : Set Vertex} {ω : AreaSeed H}
    (hpass : areaPass H x B ω) (hn : 0 < H/64) (b : Fin 4) : anchor H x ω b ∉ B := by
  intro hb
  have hm := mem_metComponents_of_mem (anchor_mem_polygon H x ω hn b) hb
  apply hpass.2 _ hm b
  intro hext
  exact hext.1 (component_mem_self hb)

theorem AreaDetourTerminationStatement_holds :
    SFLean.Full.Routes.AreaDetourTerminationStatement := by
  intro H hH x B ω hpass b
  have hn : 0 < H/64 := by omega
  have hpath := areaSegment_anchors H x ω b
  have hcomponents : ∀ z ∈ areaSegment H x ω b, z ∈ B → (component 1 B z).Finite ∧
      anchor H x ω b ∈ exterior (component 1 B z) ∧
      anchor H x ω (b+1) ∈ exterior (component 1 B z) := by
    intro z hz hzB
    have hm := mem_metComponents_of_mem (segment_subset_polygon H x ω hn b hz) hzB
    refine ⟨hpass.1.1 _ hm, ?_, ?_⟩
    · by_contra he
      exact hpass.2 _ hm b he
    · by_contra he
      exact hpass.2 _ hm (b+1) he
  have h := detour_path hpath hcomponents (anchor_good hpass hn b)
    (anchor_good hpass hn (b+1))
  exact ⟨h.1, h.2.1.trans hpath.2.1.symm, h.2.2.1.trans hpath.2.2.1.symm, h.2.2.2⟩

end SFLean.Full.Routes.Fix.Reuse.RTW075
