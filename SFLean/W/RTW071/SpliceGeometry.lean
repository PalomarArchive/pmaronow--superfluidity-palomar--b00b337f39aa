module

public import SFLean.W.RTW071.ShellChoice
public import SFLean.W.RTW071.SpliceLists

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW071

theorem badIndices_first {B : Set Vertex} {W : List Vertex} {k : ℕ} {ks : List ℕ}
    (h : badIndices B W = k :: ks) :
    k < W.length ∧ atCell W k ∈ B ∧ ∀ i < k, atCell W i ∉ B := by
  have hk : k ∈ badIndices B W := by rw [h]; simp
  have hkm := List.mem_filter.mp hk
  have hklt := List.mem_range.mp hkm.1
  have hkle : ∀ i ∈ badIndices B W, k ≤ i := by
    have ho : (badIndices B W).Pairwise (· ≤ ·) := List.pairwise_le_range.filter _
    intro i hi
    have hh := ho.rel_head hi
    simpa only [h, List.head_cons] using hh
  refine ⟨hklt, of_decide_eq_true hkm.2, ?_⟩
  intro i hik hi
  have him : i ∈ badIndices B W := List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega), decide_eq_true hi⟩
  have := hkle i him
  omega

theorem atCell_first {W : List Vertex} {a : Vertex} (h : W.head? = some a) :
    atCell W 0 = a := by
  unfold atCell
  rw [← List.head?_eq_getElem?, h]
  rfl

theorem atCell_last {W : List Vertex} {a : Vertex} (h : W.getLast? = some a) :
    atCell W (W.length-1) = a := by
  unfold atCell
  rw [← List.getLast?_eq_getElem?, h]
  rfl

theorem spliceStep_spec {B : Set Vertex} {W : List Vertex} {a b : Vertex}
    (hw : openWalk W) (hhead : W.head? = some a) (hlast : W.getLast? = some b)
    {k : ℕ} {ks : List ℕ} (hbad : badIndices B W = k :: ks)
    (hfinite : (component 1 B (atCell W k)).Finite)
    (ha : a ∈ exterior (component 1 B (atCell W k)))
    (hb : b ∈ exterior (component 1 B (atCell W k))) :
    openWalk (spliceStep B W) ∧ (spliceStep B W).head? = some a ∧
      (spliceStep B W).getLast? = some b ∧
      ∀ z ∈ spliceStep B W, z ∈ W ∨ z ∈ shell (component 1 B (atCell W k)) := by
  let C := component 1 B (atCell W k)
  let L := (List.range W.length).filter fun i => atCell W i ∈ C
  let j := L.getLast?.getD k
  obtain ⟨hk, hkB, hfirst⟩ := badIndices_first hbad
  have hkC : atCell W k ∈ C := reaches_refl hkB
  have hCsub : C ⊆ B := component_subset B _
  have hkL : k ∈ L := by simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hk, hkC⟩
  have hLne : L ≠ [] := List.ne_nil_of_mem hkL
  have hjdef : j = L.getLast hLne := by simp only [j, List.getLast?_eq_some_getLast hLne, Option.getD_some]
  have hjL : j ∈ L := hjdef ▸ L.getLast_mem hLne
  have hmax : ∀ i ∈ L, i ≤ j := by
    intro i hi
    have ho : L.Pairwise (· ≤ ·) := List.pairwise_le_range.filter _
    simpa only [hjdef] using ho.rel_getLast hi
  have hj : j < W.length := List.mem_range.mp (List.mem_filter.mp hjL).1
  have hjC : atCell W j ∈ C := of_decide_eq_true (List.mem_filter.mp hjL).2
  have hkj : k ≤ j := hmax k hkL
  have hkpos : 0 < k := by
    by_contra hn
    have he : k = 0 := by omega
    have haC : a ∉ C := ha.1
    apply haC
    simpa only [he, atCell_first hhead] using hkC
  have hjend : j + 1 < W.length := by
    by_contra hn
    have he : j = W.length-1 := by omega
    have hbC : b ∉ C := hb.1
    apply hbC
    simpa only [he, atCell_last hlast] using hjC
  have hprefix : ∀ i, 0 ≤ i → i ≤ k-1 → atCell W i ∈ Cᶜ := by
    intro i _ hi hmem
    exact hfirst i (by omega) (hCsub hmem)
  have hentry : atCell W (k-1) ∈ exterior C := by
    have hr := openWalk_nnReach hw (i := 0) (j := k-1) (by omega) (by omega) hprefix
    apply exterior_of_nnReach (x := a) ha
    simpa only [atCell_first hhead] using hr
  have hsuffix : ∀ i, j+1 ≤ i → i ≤ W.length-1 → atCell W i ∈ Cᶜ := by
    intro i hi hil hmem
    have hiL : i ∈ L := by
      simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by omega, hmem⟩
    have := hmax i hiL
    omega
  have hexit : atCell W (j+1) ∈ exterior C := by
    have hr := openWalk_nnReach hw (i := j+1) (j := W.length-1) (by omega) (by omega) hsuffix
    apply exterior_of_nnReach (x := b) hb
    simpa only [atCell_last hlast] using nnReach_symm hr
  have hentryShell : atCell W (k-1) ∈ shell C := by
    refine ⟨hentry, atCell W k, hkC, ?_⟩
    have he : k-1+1=k := by omega
    have hf := hw (k-1) (by omega)
    rw [he] at hf
    exact (integer_dist_one _ _).mpr (face_rangeAdj hf)
  have hexitShell : atCell W (j+1) ∈ shell C := by
    refine ⟨hexit, atCell W j, hjC, ?_⟩
    rw [dist_symm]
    exact (integer_dist_one _ _).mpr (face_rangeAdj (hw j hjend))
  have hpath := shellPath_in_shell hfinite (component_connected hkB) hentryShell hexitShell
  have hstep : spliceStep B W = W.take (k-1) ++
      shellPath C (atCell W (k-1)) (atCell W (j+1)) ++ W.drop (j+2) := by
    simp only [spliceStep, hbad]
    rfl
  rw [hstep]
  have hrep := replace_arc hw hhead hlast (i := k-1) (j := j+1)
    (by omega) hjend hpath.1 hpath.2.1 hpath.2.2.1
  refine ⟨hrep.1, hrep.2.1, hrep.2.2, ?_⟩
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · exact Or.inl (List.mem_of_mem_take hz)
    · exact Or.inr (hpath.2.2.2 hz)
  · exact Or.inl (List.mem_of_mem_drop hz)

end SFLean.Full.W.RTW071
