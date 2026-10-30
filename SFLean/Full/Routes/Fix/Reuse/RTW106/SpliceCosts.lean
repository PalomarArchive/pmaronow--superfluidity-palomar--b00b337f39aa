module

-- Reused proof work from RTW106.
public import SFLean.Full.Routes.Fix.Reuse.RTW106.ComponentCosts
public import Mathlib.Data.List.Pairwise

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW106

open SFLean.Full.Routes

theorem vertex_dist_symm (x y : Vertex) : dist x y = dist y x := by
  change Finset.univ.sup (fun i : Fin 3 => (intCoord x i - intCoord y i).natAbs) =
    Finset.univ.sup (fun i : Fin 3 => (intCoord y i - intCoord x i).natAbs)
  congr 1
  funext i
  rw [show intCoord x i - intCoord y i = -(intCoord y i - intCoord x i) by omega,
    Int.natAbs_neg]

theorem component_self {B : Set Vertex} {x : Vertex} (hx : x ∈ B) :
    x ∈ component 1 B x := ⟨hx, hx, .refl⟩

theorem shell_component_good (B : Set Vertex) (x : Vertex) :
    shell (component 1 B x) ⊆ Bᶜ := by
  rintro z ⟨hz, y, hy, hzy⟩ hzB
  apply hz.1
  refine ⟨hy.1, hzB, hy.2.2.tail ?_⟩
  refine ⟨hy.2.1, hzB, ?_, ?_⟩
  · intro he
    exact hz.1 (he ▸ hy)
  · rw [vertex_dist_symm]
    exact hzy.le

theorem atCell_getElem (W : List Vertex) (i : ℕ) (hi : i < W.length) :
    atCell W i = W[i] := by simp [atCell, hi]

theorem badIndex_head {B : Set Vertex} {W : List Vertex} {k : ℕ} {ks : List ℕ}
    (h : badIndices B W = k :: ks) :
    k < W.length ∧ atCell W k ∈ B ∧
      ∀ i < k, i < W.length → atCell W i ∉ B := by
  have hk : k ∈ badIndices B W := by rw [h]; exact List.mem_cons_self
  have hk' : k < W.length ∧ atCell W k ∈ B := by
    simpa only [badIndices, List.mem_filter, List.mem_range, decide_eq_true_eq] using hk
  refine ⟨hk'.1, hk'.2, ?_⟩
  have hp : (badIndices B W).Pairwise (· ≤ ·) :=
    List.pairwise_le_range.filter _
  rw [h, List.pairwise_cons] at hp
  intro i hik hi hiB
  have hm : i ∈ badIndices B W := by simp [badIndices, hi, hiB]
  rw [h, List.mem_cons] at hm
  rcases hm with rfl | hm
  · omega
  · have := hp.1 i hm
    omega

theorem before_first_bad_good {B : Set Vertex} {W : List Vertex} {k : ℕ} {ks : List ℕ}
    (h : badIndices B W = k :: ks) : cells (W.take (k - 1)) ⊆ Bᶜ := by
  intro z hz hzB
  obtain ⟨i, hi, hiz⟩ := List.mem_take_iff_getElem.mp hz
  have hiW : i < W.length := lt_of_lt_of_le hi (min_le_right _ _)
  have hik : i < k := by omega
  apply (badIndex_head h).2.2 i hik hiW
  simpa only [atCell_getElem W i hiW, hiz] using hzB

theorem last_component_bound {B : Set Vertex} {W : List Vertex} {k : ℕ} {ks : List ℕ}
    (h : badIndices B W = k :: ks) :
    let C := component 1 B (atCell W k)
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    ∀ i < W.length, atCell W i ∈ C → i ≤ j := by
  dsimp only
  let L := (List.range W.length).filter fun l => atCell W l ∈ component 1 B (atCell W k)
  have hk : k ∈ L := by
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨(badIndex_head h).1, component_self (badIndex_head h).2.1⟩
  have hL : L ≠ [] := List.ne_nil_of_mem hk
  have hp : L.Pairwise (· ≤ ·) :=
    List.pairwise_le_range.filter _
  intro i hi hiC
  have hiL : i ∈ L := by simp [L, hi, hiC]
  have hb := hp.rel_getLast hiL
  change i ≤ L.getLast?.getD k
  simpa only [List.getLast?_eq_some_getLast hL, Option.getD_some] using hb

theorem after_last_component_avoids {B : Set Vertex} {W : List Vertex}
    {k : ℕ} {ks : List ℕ} (h : badIndices B W = k :: ks) :
    let C := component 1 B (atCell W k)
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    cells (W.drop (j + 2)) ⊆ Cᶜ := by
  dsimp only
  let j := ((List.range W.length).filter fun l =>
    atCell W l ∈ component 1 B (atCell W k)).getLast?.getD k
  change cells (W.drop (j + 2)) ⊆ _
  intro z hz hzC
  obtain ⟨i, hi, hiz⟩ := List.mem_drop_iff_getElem.mp hz
  have hiW : j + 2 + i < W.length := by omega
  have hz' : atCell W (j + 2 + i) ∈ component 1 B (atCell W k) := by
    simpa only [atCell_getElem W (j + 2 + i) hiW, hiz] using hzC
  have hb := last_component_bound h (j + 2 + i) hiW hz'
  change j + 2 + i ≤ j at hb
  omega

theorem splice_metComponents_subset_erase {B : Set Vertex} {W : List Vertex}
    {k : ℕ} {ks : List ℕ} (h : badIndices B W = k :: ks)
    (hgood :
      let C := component 1 B (atCell W k)
      let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
      cells (shellPath C (atCell W (k - 1)) (atCell W (j + 1))) ⊆ Bᶜ) :
    metComponents B (spliceStep B W) ⊆
      (metComponents B W).erase (component 1 B (atCell W k)) := by
  intro D hD
  simp only [metComponents, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hD
  obtain ⟨z, ⟨hz, hzB⟩, rfl⟩ := hD
  simp only [spliceStep, h, List.mem_append] at hz
  rcases hz with (hz | hz) | hz
  · exact ((before_first_bad_good h hz) hzB).elim
  · exact (hgood hz hzB).elim
  · apply Finset.mem_erase.mpr
    constructor
    · intro he
      have hzC := component_self hzB
      rw [he] at hzC
      exact after_last_component_avoids h hz hzC
    · simp only [metComponents, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨z, ⟨List.mem_of_mem_drop hz, hzB⟩, rfl⟩

theorem splice_componentCost_decreases {B : Set Vertex} {W : List Vertex}
    {k : ℕ} {ks : List ℕ} (h : badIndices B W = k :: ks)
    (hgood :
      let C := component 1 B (atCell W k)
      let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
      cells (shellPath C (atCell W (k - 1)) (atCell W (j + 1))) ⊆ Bᶜ) :
    componentCost B (spliceStep B W) + (component 1 B (atCell W k)).ncard ^ 2 ≤
      componentCost B W := by
  apply erased_cost _ (splice_metComponents_subset_erase h hgood)
  simp only [metComponents, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  refine ⟨atCell W k, ⟨?_, (badIndex_head h).2.1⟩, rfl⟩
  rw [atCell_getElem W k (badIndex_head h).1]
  exact List.getElem_mem _

theorem splice_length_le {B : Set Vertex} {W : List Vertex}
    {k : ℕ} {ks : List ℕ} (h : badIndices B W = k :: ks) :
    let C := component 1 B (atCell W k)
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    (spliceStep B W).length ≤
      W.length + (shellPath C (atCell W (k - 1)) (atCell W (j + 1))).length := by
  dsimp only
  have hk := (badIndex_head h).1
  have hkj := last_component_bound h k hk (component_self (badIndex_head h).2.1)
  simp only [spliceStep, h, List.length_append, List.length_take, List.length_drop]
  omega

theorem detour_cost_bound (B : Set Vertex) (W : List Vertex)
    (hpath : ∀ t < W.length, ∀ k ks,
      badIndices B ((spliceStep B)^[t] W) = k :: ks →
      let P := (spliceStep B)^[t] W
      let C := component 1 B (atCell P k)
      let j := ((List.range P.length).filter fun l => atCell P l ∈ C).getLast?.getD k
      cells (shellPath C (atCell P (k - 1)) (atCell P (j + 1))) ⊆ Bᶜ ∧
      (shellPath C (atCell P (k - 1)) (atCell P (j + 1))).length ≤ 26 * C.ncard)
    (harea : ∀ t < W.length, ∀ k ks,
      badIndices B ((spliceStep B)^[t] W) = k :: ks →
      |arcArea (spliceStep B ((spliceStep B)^[t] W)) -
        arcArea ((spliceStep B)^[t] W)| ≤
      64 * ((component 1 B (atCell ((spliceStep B)^[t] W) k)).ncard : ℝ) ^ 2) :
    (detour B W).length ≤ W.length + 26 * componentCost B W ∧
      |arcArea (detour B W) - arcArea W| ≤ 64 * componentCost B W := by
  constructor
  · apply length_iterate_bound B W W.length (componentCost B)
    intro t ht
    cases hbad : badIndices B ((spliceStep B)^[t] W) with
    | nil => simp only [spliceStep, hbad]; omega
    | cons k ks =>
      obtain ⟨hg, hl⟩ := hpath t ht k ks hbad
      have hd := splice_componentCost_decreases hbad hg
      have hs := splice_length_le hbad
      have hm : (component 1 B (atCell ((spliceStep B)^[t] W) k)).ncard ≤
          (component 1 B (atCell ((spliceStep B)^[t] W) k)).ncard ^ 2 := by
        nlinarith
      dsimp only at hl hs
      omega
  · apply arcArea_iterate_bound B W W.length (componentCost B)
    intro t ht
    cases hbad : badIndices B ((spliceStep B)^[t] W) with
    | nil => simp only [spliceStep, hbad, sub_self, abs_zero, mul_zero]; exact le_rfl
    | cons k ks =>
      have hd := splice_componentCost_decreases hbad (hpath t ht k ks hbad).1
      have hd' :
          (componentCost B (spliceStep B ((spliceStep B)^[t] W)) : ℝ) +
            ((component 1 B (atCell ((spliceStep B)^[t] W) k)).ncard : ℝ) ^ 2 ≤
          componentCost B ((spliceStep B)^[t] W) := by exact_mod_cast hd
      have hs := harea t ht k ks hbad
      linarith

theorem areaSegment_cells_subset_polygon (H : ℕ) (x : Vertex) (ω : AreaSeed H)
    (b : Fin 4) : cells (areaSegment H x ω b).dropLast ⊆ cells (polygon H x ω) := by
  intro z hz
  apply List.mem_flatMap.mpr
  exact ⟨b, List.mem_finRange b, hz⟩

theorem areaSegment_detour_cost_bound (hsingle : AreaSingleSpliceStatement)
    (H : ℕ) (hH : 2 ^ 14 ≤ H) (x : Vertex) (B : Set Vertex) (ω : AreaSeed H)
    (hp : areaPass H x B ω) (b : Fin 4)
    (hpath : ∀ t < (areaSegment H x ω b).length, ∀ k ks,
      badIndices B ((spliceStep B)^[t] (areaSegment H x ω b)) = k :: ks →
      let P := (spliceStep B)^[t] (areaSegment H x ω b)
      let C := component 1 B (atCell P k)
      let j := ((List.range P.length).filter fun l => atCell P l ∈ C).getLast?.getD k
      pathIn (shell C) (atCell P (k - 1)) (atCell P (j + 1))
        (shellPath C (atCell P (k - 1)) (atCell P (j + 1))) ∧
      (shellPath C (atCell P (k - 1)) (atCell P (j + 1))).length ≤ 26 * C.ncard) :
    (detour B (areaSegment H x ω b)).length ≤
        (areaSegment H x ω b).length + 26 * componentCost B (areaSegment H x ω b) ∧
      |arcArea (detour B (areaSegment H x ω b)) - arcArea (areaSegment H x ω b)| ≤
        64 * componentCost B (areaSegment H x ω b) := by
  apply detour_cost_bound
  · intro t ht k ks hbad
    obtain ⟨hs, hl⟩ := hpath t ht k ks hbad
    exact ⟨fun z hz => shell_component_good B _ (hs.2.2.2 hz), hl⟩
  · intro t ht k ks hbad
    exact hsingle H hH x B ω hp b t ht.le k ks hbad

theorem four_length_costs_le (B : Set Vertex) (P : List Vertex)
    (S T : Fin 4 → List Vertex) (hS : ∀ b, cells (S b) ⊆ cells P)
    (h : ∀ b, (T b).length ≤ (S b).length + 26 * componentCost B (S b)) :
    ∑ b : Fin 4, (T b).length ≤
      (∑ b : Fin 4, (S b).length) + 104 * componentCost B P := by
  have hc : ∑ b : Fin 4, componentCost B (S b) ≤ 4 * componentCost B P := by
    calc
      _ ≤ ∑ _ : Fin 4, componentCost B P :=
        Finset.sum_le_sum (fun b _ => componentCost_mono (hS b))
      _ = 4 * componentCost B P := by simp
  calc
    _ ≤ ∑ b : Fin 4, ((S b).length + 26 * componentCost B (S b)) :=
      Finset.sum_le_sum (fun b _ => h b)
    _ = (∑ b : Fin 4, (S b).length) + 26 * ∑ b : Fin 4, componentCost B (S b) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by omega

theorem four_component_costs_le (B : Set Vertex) (P : List Vertex)
    (S : Fin 4 → List Vertex) (hS : ∀ b, cells (S b) ⊆ cells P) :
    ∑ b : Fin 4, componentCost B (S b) ≤ 4 * componentCost B P := by
  calc
    _ ≤ ∑ _ : Fin 4, componentCost B P :=
      Finset.sum_le_sum (fun b _ => componentCost_mono (hS b))
    _ = 4 * componentCost B P := by simp

theorem four_area_errors_le (B : Set Vertex) (P : List Vertex)
    (S T : Fin 4 → List Vertex) (hS : ∀ b, cells (S b) ⊆ cells P)
    (h : ∀ b, |arcArea (T b) - arcArea (S b)| ≤ 64 * componentCost B (S b)) :
    |(∑ b : Fin 4, arcArea (T b)) - ∑ b : Fin 4, arcArea (S b)| ≤
      256 * componentCost B P := by
  have hc : ((∑ b : Fin 4, componentCost B (S b) : ℕ) : ℝ) ≤
      4 * componentCost B P := by exact_mod_cast four_component_costs_le B P S hS
  calc
    _ = |∑ b : Fin 4, (arcArea (T b) - arcArea (S b))| := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ b : Fin 4, |arcArea (T b) - arcArea (S b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : Fin 4, 64 * (componentCost B (S b) : ℝ) := Finset.sum_le_sum (fun b _ => h b)
    _ = 64 * (∑ b : Fin 4, componentCost B (S b) : ℕ) := by
      simp only [Nat.cast_sum, Finset.mul_sum]
    _ ≤ 256 * componentCost B P := by linarith

end SFLean.Full.Routes.Fix.Reuse.RTW106
