module

-- Reused proof work from RTW075.
public import SFLean.Full.Routes.Fix.Reuse.RTW075.Segments

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.Routes.Fix.Reuse.RTW075
open SFLean.Full.Routes

theorem atCell_head {W : List Vertex} {a : Vertex} (h : W.head? = some a) : atCell W 0 = a := by
  cases W with
  | nil => cases h
  | cons x W => exact Option.some.inj h

theorem atCell_last {W : List Vertex} {b : Vertex} (h : W.getLast? = some b) :
    atCell W (W.length-1) = b := by
  rw [List.getLast?_eq_getElem?] at h
  simp only [atCell, h, Option.getD_some]

theorem atCell_mem {W : List Vertex} {i : ℕ} (hi : i < W.length) : atCell W i ∈ W := by
  rw [atCell_getElem W i hi]
  exact List.getElem_mem hi

theorem nnReach_symm {C : Set Vertex} {a b : Vertex} (h : nnReach C a b) : nnReach C b a := by
  refine ⟨h.2.1, h.1, ?_⟩
  apply (nn_chain_dictionary C b a).mpr
  exact OAI.HardSphere.Lattice.withinReach_symm
    (fun _ _ => OAI.HardSphere.Lattice.nearestStep_symm)
    ((nn_chain_dictionary C a b).mp h.2.2)

theorem walk_reach_interval {W : List Vertex} (hW : openWalk W) {C : Set Vertex}
    (i j : ℕ) (hij : i ≤ j) (hj : j < W.length)
    (hC : ∀ k, i ≤ k → k ≤ j → atCell W k ∈ C) :
    nnReach C (atCell W i) (atCell W j) := by
  refine ⟨hC i le_rfl hij, hC j hij le_rfl, ?_⟩
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i
    exact .refl
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; exact .refl
    · have hij' : i ≤ j := by omega
      have hC' : ∀ k, i ≤ k → k ≤ j → atCell W k ∈ C :=
        fun k hk hkj => hC k hk (by omega)
      exact (ih hij' (by omega) hC').tail
        ⟨hC j hij' (by omega), hC (j+1) hij le_rfl, hW j hj⟩

theorem face_dist_one {x y : Vertex} (h : face x y) : SFLean.Full.Routes.dist x y = 1 :=
  (dist_one_dictionary x y).mpr
    (OAI.HardSphere.Lattice.nearestStep_star ((face_dictionary x y).mp h))

theorem bad_first {B : Set Vertex} {W : List Vertex} {k : ℕ} {ks : List ℕ}
    (he : badIndices B W = k :: ks) :
    k < W.length ∧ atCell W k ∈ B ∧ ∀ i < k, atCell W i ∉ B := by
  have hk : k ∈ badIndices B W := by rw [he]; exact List.mem_cons_self
  have hkm : k < W.length ∧ atCell W k ∈ B := by
    simpa only [badIndices, List.mem_filter, List.mem_range, decide_eq_true_eq] using hk
  refine ⟨hkm.1, hkm.2, ?_⟩
  intro i hik hiB
  have hi : i ∈ badIndices B W := by
    simp only [badIndices, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hiB⟩
  have hp : (badIndices B W).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  rw [he] at hi hp
  rcases List.mem_cons.mp hi with rfl | hi
  · omega
  · have hki := (List.pairwise_cons.mp hp).1 i hi
    omega

def lastComponentIndex (B : Set Vertex) (W : List Vertex) (k : ℕ) : ℕ :=
  ((List.range W.length).filter fun l => atCell W l ∈ component 1 B (atCell W k)).getLast?.getD k

theorem last_component_index {B : Set Vertex} {W : List Vertex} {k : ℕ}
    (hk : k < W.length) (hb : atCell W k ∈ B) :
    k ≤ lastComponentIndex B W k ∧ lastComponentIndex B W k < W.length ∧
    atCell W (lastComponentIndex B W k) ∈ component 1 B (atCell W k) ∧
    ∀ i, lastComponentIndex B W k < i → i < W.length →
      atCell W i ∉ component 1 B (atCell W k) := by
  let L := (List.range W.length).filter fun l => atCell W l ∈ component 1 B (atCell W k)
  have hkm : k ∈ L := by simp [L, hk, component_mem_self hb]
  have hne : L ≠ [] := List.ne_nil_of_mem hkm
  have he : lastComponentIndex B W k = L.getLast hne := by
    change L.getLast?.getD k = L.getLast hne
    rw [List.getLast?_eq_some_getLast hne]
    rfl
  have hlast := L.getLast_mem hne
  have hspec : L.getLast hne < W.length ∧
      atCell W (L.getLast hne) ∈ component 1 B (atCell W k) := by
    simpa only [L, List.mem_filter, List.mem_range, decide_eq_true_eq] using hlast
  have hsort : L.Pairwise (· ≤ ·) :=
    (List.pairwise_lt_range.filter _).imp (fun h => h.le)
  rw [he]
  refine ⟨hsort.rel_getLast hkm, hspec.1, hspec.2, ?_⟩
  intro i hi hiW hiC
  have him : i ∈ L := by simp [L, hiW, hiC]
  have hle := hsort.rel_getLast him
  omega

theorem replacement_path {W R : List Vertex} {a b : Vertex} {k j : ℕ}
    (hW : pathIn Set.univ a b W) (hk : 1 ≤ k) (hkj : k ≤ j) (hj : j+1 < W.length)
    (hR : pathIn Set.univ (atCell W (k-1)) (atCell W (j+1)) R) :
    pathIn Set.univ a b (W.take (k-1) ++ R ++ W.drop (j+2)) := by
  have hc := (openWalk_iff_chain _).mp hW.1
  have hnR : R ≠ [] := by intro he; have hh := hR.2.1; rw [he] at hh; cases hh
  have hA : (W.take (k-1) ++ [atCell W (k-1)]).IsChain face := by
    rw [atCell_getElem W (k-1) (by omega), ← List.take_succ_eq_append_getElem (by omega)]
    exact hc.take _
  have hD : (atCell W (j+1) :: W.drop (j+2)).IsChain face := by
    rw [atCell_getElem W (j+1) hj, ← List.drop_eq_getElem_cons hj]
    exact hc.drop _
  have hleft := chain_replace_head hA ((openWalk_iff_chain _).mp hR.1) hR.2.1
  have hright := chain_replace_last ((openWalk_iff_chain _).mp hR.1) hR.2.2.1 hD
  refine ⟨(openWalk_iff_chain _).mpr (hleft.append_overlap hright hnR), ?_, ?_,
    Set.subset_univ _⟩
  · rw [List.append_assoc]
    by_cases he : k = 1
    · simp only [he, Nat.sub_self, List.take_zero, List.nil_append]
      rw [List.head?_append_of_ne_nil _ hnR, hR.2.1]
      simp only [he, Nat.sub_self, atCell_head hW.2.1]
    · have hne : W.take (k-1) ≠ [] := by
        intro hn
        rcases List.take_eq_nil_iff.mp hn with hn | hn
        · omega
        · have hh := hW.2.1
          rw [hn] at hh
          cases hh
      rw [List.head?_append_of_ne_nil _ hne, List.head?_take]
      simpa only [ite_eq_right (by omega : ¬ k-1 = 0)] using hW.2.1
  · by_cases he : W.length ≤ j+2
    · have heq : j+1 = W.length-1 := by omega
      rw [List.drop_eq_nil_of_le he, List.append_nil,
        List.getLast?_append_of_ne_nil _ hnR, hR.2.2.1, heq, atCell_last hW.2.2.1]
    · have hne : W.drop (j+2) ≠ [] := by simpa using he
      rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_drop, ite_eq_right he]
      exact hW.2.2.1

def badCount (B : Set Vertex) (W : List Vertex) : ℕ :=
  (W.filter fun z => z ∈ B).length

theorem filter_nil_of_good {B : Set Vertex} {W : List Vertex} (h : cells W ⊆ Bᶜ) :
    (W.filter fun z => z ∈ B) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro z hz
  simpa only [decide_eq_true_eq, Set.mem_compl_iff] using h hz

theorem badCount_zero_iff {B : Set Vertex} {W : List Vertex} :
    badCount B W = 0 ↔ cells W ⊆ Bᶜ := by
  simp only [badCount, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  rfl

theorem badIndices_nil_iff {B : Set Vertex} {W : List Vertex} :
    badIndices B W = [] ↔ cells W ⊆ Bᶜ := by
  constructor
  · intro he z hz hzB
    obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem hz
    have him : i ∈ badIndices B W := by
      simp only [badIndices, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hi, by rwa [atCell_getElem W i hi, hzi]⟩
    simp only [he, List.not_mem_nil] at him
  · intro h
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have hiW : i < W.length := List.mem_range.mp hi
    simpa only [decide_eq_true_eq, Set.mem_compl_iff] using h (atCell_mem hiW)

theorem replacement_badCount {B : Set Vertex} {W R : List Vertex} {k j : ℕ}
    (hk : k < W.length) (hkj : k ≤ j) (hb : atCell W k ∈ B)
    (hpre : cells (W.take (k-1)) ⊆ Bᶜ) (hR : cells R ⊆ Bᶜ) :
    badCount B (W.take (k-1) ++ R ++ W.drop (j+2)) < badCount B W := by
  have hx : atCell W k ∈ W.take (j+2) := by
    rw [List.mem_take_iff_getElem]
    exact ⟨k, by omega, by rw [atCell_getElem W k hk]⟩
  have hmem : atCell W k ∈ ((W.take (j+2)).filter fun z => z ∈ B) := by
    simpa only [List.mem_filter, decide_eq_true_eq] using And.intro hx hb
  have hpos := List.length_pos_of_mem hmem
  have hlen : badCount B W = badCount B (W.take (j+2)) + badCount B (W.drop (j+2)) := by
    conv_lhs => rw [← List.take_append_drop (j+2) W]
    simp only [badCount, List.filter_append, List.length_append]
  simp only [badCount, List.filter_append, filter_nil_of_good hpre, filter_nil_of_good hR,
    List.nil_append]
  dsimp [badCount] at hlen
  omega


end SFLean.Full.Routes.Fix.Reuse.RTW075
