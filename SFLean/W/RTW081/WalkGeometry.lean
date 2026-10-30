module

public import SFLean.W.RTW081.ShellPaths

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW081

theorem face_symm {a b : Vertex} (h : face a b) : face b a :=
  (face_dictionary b a).mpr (OAI.HardSphere.Lattice.nearestStep_symm
    ((face_dictionary a b).mp h))

theorem face_dist {a b : Vertex} (h : face a b) : Routes.dist a b = 1 := by
  obtain ⟨i, hi, he⟩ := h
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases hj : j = i
    · subst j; exact hi.le
    · simp [coordDist, he j hj]
  · exact hi ▸ Finset.le_sup (f := coordDist a b) (Finset.mem_univ i)

theorem nnReach_symm {C : Set Vertex} {a b : Vertex} (h : nnReach C a b) : nnReach C b a :=
  ⟨h.2.1, h.1, rtc_reverse (fun _ _ hab => ⟨hab.2.1, hab.1, face_symm hab.2.2⟩) h.2.2⟩

theorem nnReach_trans {C : Set Vertex} {a b c : Vertex}
    (h : nnReach C a b) (h' : nnReach C b c) : nnReach C a c :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

theorem exterior_reach {C : Set Vertex} {a b : Vertex}
    (ha : a ∈ exterior C) (h : nnReach Cᶜ a b) : b ∈ exterior C := by
  refine ⟨h.2.1, ha.2.mono ?_⟩
  intro z hz
  exact nnReach_trans (nnReach_symm h) hz

theorem exterior_step {C : Set Vertex} {a b : Vertex}
    (ha : a ∈ exterior C) (hb : b ∉ C) (hab : face a b) : b ∈ exterior C :=
  exterior_reach ha ⟨ha.1, hb, .single ⟨ha.1, hb, hab⟩⟩

theorem atCell_eq {W : List Vertex} {i : ℕ} (hi : i < W.length) : atCell W i = W[i] := by
  simp only [atCell, List.getElem?_eq_getElem hi, Option.getD_some]

theorem atCell_mem {W : List Vertex} {i : ℕ} (hi : i < W.length) : atCell W i ∈ W := by
  rw [atCell_eq hi]
  exact List.getElem_mem hi

theorem bad_first {B : Set Vertex} {W : List Vertex} {k : ℕ} {ks : List ℕ}
    (h : badIndices B W = k :: ks) : k < W.length ∧ atCell W k ∈ B ∧
      ∀ i < k, atCell W i ∉ B := by
  have hm : k ∈ badIndices B W := by rw [h]; simp
  have hk : k < W.length ∧ atCell W k ∈ B := by
    simpa only [badIndices, List.mem_filter, List.mem_range, decide_eq_true_eq] using hm
  refine ⟨hk.1, hk.2, ?_⟩
  intro i hi hB
  have him : i ∈ badIndices B W := by
    simp only [badIndices, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hi.trans hk.1, hB⟩
  have hs : (badIndices B W).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  rw [h] at hs him
  rcases List.mem_cons.mp him with he | him
  · omega
  · have := (List.pairwise_cons.mp hs).1 i him
    omega

theorem last_visit {C : Set Vertex} {W : List Vertex} {k : ℕ}
    (hk : k < W.length) (hC : atCell W k ∈ C) :
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    k ≤ j ∧ j < W.length ∧ atCell W j ∈ C ∧
      ∀ i, j < i → i < W.length → atCell W i ∉ C := by
  let L := (List.range W.length).filter fun l => atCell W l ∈ C
  have hkm : k ∈ L := by simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hk,hC⟩
  have hne : L ≠ [] := List.ne_nil_of_mem hkm
  have hlast : L.getLast?.getD k = L.getLast hne := by
    rw [List.getLast?_eq_some_getLast hne, Option.getD_some]
  change k ≤ L.getLast?.getD k ∧ _
  rw [hlast]
  have hmem : L.getLast hne < W.length ∧ atCell W (L.getLast hne) ∈ C := by
    simpa only [L, List.mem_filter, List.mem_range, decide_eq_true_eq] using List.getLast_mem hne
  have hs : L.Pairwise (· ≤ ·) := List.pairwise_le_range.filter _
  have hmax : ∀ i ∈ L, i ≤ L.getLast hne := by
    intro i hi
    have hpair := List.pairwise_append.mp (show
      (L.dropLast ++ [L.getLast hne]).Pairwise (· ≤ ·) by
        simpa only [List.dropLast_append_getLast hne] using hs)
    rcases (List.mem_append.mp (show i ∈ L.dropLast ++ [L.getLast hne] by
      simpa only [List.dropLast_append_getLast hne] using hi)) with hi | hi
    · exact hpair.2.2 i hi _ (by simp)
    · exact (List.mem_singleton.mp hi).le
  refine ⟨hmax k hkm, hmem.1, hmem.2, ?_⟩
  intro i hji hi hci
  have := hmax i (by simpa only [L, List.mem_filter, List.mem_range, decide_eq_true_eq] using And.intro hi hci)
  omega

theorem prefix_exterior {C : Set Vertex} {W : List Vertex}
    (hW : W.IsChain face) {a : Vertex} (ha : W.head? = some a) (haC : a ∈ exterior C)
    {i : ℕ} (hi : i < W.length) (havoid : ∀ j ≤ i, atCell W j ∉ C) :
    atCell W i ∈ exterior C := by
  induction i with
  | zero =>
    have he : atCell W 0 = a := by simp only [atCell, ← List.head?_eq_getElem?, ha, Option.getD_some]
    exact he ▸ haC
  | succ i ih =>
    have hi' : i < W.length := by omega
    have hp := ih hi' (fun j hj => havoid j (by omega))
    exact exterior_step hp (havoid (i+1) le_rfl) (by
      have hh := List.isChain_iff_getElem.mp hW i hi
      simpa only [atCell_eq hi', atCell_eq hi] using hh)

theorem suffix_exterior {C : Set Vertex} {W : List Vertex}
    (hW : W.IsChain face) {b : Vertex} (hb : W.getLast? = some b) (hbC : b ∈ exterior C)
    {i : ℕ} (hi : i < W.length) (havoid : ∀ j, i ≤ j → j < W.length → atCell W j ∉ C) :
    atCell W i ∈ exterior C := by
  have hc : (W.drop i).IsChain (fun a b => a ∉ C ∧ b ∉ C ∧ face a b) := by
    apply (hW.drop i).imp_of_mem_imp
    intro a b ha hb hab
    constructor
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      have hji : i+j < W.length := by simp only [List.length_drop] at hj; omega
      simpa only [atCell_eq hji, List.getElem_drop] using havoid (i+j) (by omega) hji
    · constructor
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        have hji : i+j < W.length := by simp only [List.length_drop] at hj; omega
        simpa only [atCell_eq hji, List.getElem_drop] using havoid (i+j) (by omega) hji
      · exact hab
  have hlast : (W.drop i).getLast? = some b := by
    rw [List.getLast?_drop, if_neg (by omega)]; exact hb
  have hfinal : ∀ hne : W.drop i ≠ [], (W.drop i).getLast hne ∈ exterior C := by
    intro hne
    rw [List.getLast_of_getLast?_eq_some hlast]
    exact hbC
  have hmem : atCell W i ∈ W.drop i := by
    have hzero : 0 < (W.drop i).length := by simp only [List.length_drop]; omega
    simpa only [List.getElem_drop, Nat.add_zero, atCell_eq hi] using List.getElem_mem hzero
  exact hc.backwards_induction (fun z => z ∈ exterior C) _
    (fun _ _ hab h => exterior_step h hab.1 (face_symm hab.2.2))
    hfinal (atCell W i) hmem

end SFLean.Full.W.RTW081
