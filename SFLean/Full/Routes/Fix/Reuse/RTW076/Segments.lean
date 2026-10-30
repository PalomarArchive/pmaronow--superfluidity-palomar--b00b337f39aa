module

-- Reused proof work from RTW076.
public import SFLean.Full.Routes.Fix.Reuse.RTW076.Splice
public import Mathlib.Data.List.Range

@[expose] public section

noncomputable section

open SFLean.Full.Routes
open scoped Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW076

def axisPoint (x : Vertex) (i : Fin 3) (d : ℤ) (k : ℕ) : Vertex :=
  ofInt fun j => intCoord x j + if j = i then Int.sign d * (k : ℤ) else 0

lemma axisPoint_coord (x : Vertex) (i : Fin 3) (d : ℤ) (k : ℕ) (j : Fin 3) :
    intCoord (axisPoint x i d k) j =
      intCoord x j + if j = i then Int.sign d * (k : ℤ) else 0 := rfl

lemma axisPoint_zero (x : Vertex) (i : Fin 3) (d : ℤ) : axisPoint x i d 0 = x := by
  apply vertexEquiv.injective
  funext j
  change intCoord (axisPoint x i d 0) j = intCoord x j
  simp [axisPoint_coord]

lemma axisPoint_step (x : Vertex) (i : Fin 3) {d : ℤ} (hd : d ≠ 0) (k : ℕ) :
    face (axisPoint x i d k) (axisPoint x i d (k + 1)) := by
  refine ⟨i, ?_, ?_⟩
  · change (intCoord (axisPoint x i d k) i -
        intCoord (axisPoint x i d (k + 1)) i).natAbs = 1
    simp only [axisPoint_coord, if_pos rfl, ite_true]
    rw [show intCoord x i + Int.sign d * (k : ℤ) -
      (intCoord x i + Int.sign d * ((k + 1 : ℕ) : ℤ)) = -Int.sign d by push_cast; ring]
    simpa only [Int.natAbs_neg] using Int.natAbs_sign_of_ne_zero hd
  · intro j hji
    change intCoord (axisPoint x i d k) j = intCoord (axisPoint x i d (k + 1)) j
    simp [axisPoint_coord, hji]

lemma axisPath (x : Vertex) (i : Fin 3) (d : ℤ) :
    pathIn Set.univ x (axisPoint x i d d.natAbs) (x :: axisTail x i d) := by
  have he : x :: axisTail x i d =
      (List.range (d.natAbs + 1)).map (axisPoint x i d) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, axisPoint_zero]
    simp [axisTail, axisPoint, List.map_map, List.map_flatMap, ← List.map_eq_flatMap,
      Function.comp_def, Nat.cast_add, Nat.cast_one]
  rw [he]
  refine ⟨(openWalk_iff_chain _).mpr ?_, ?_, ?_, Set.subset_univ _⟩
  · rw [List.isChain_map, List.isChain_range_succ]
    intro k hk
    exact axisPoint_step x i (by intro hd; simp [hd] at hk) k
  · simp [List.head?_map, List.head?_range, axisPoint_zero]
  · simp [List.getLast?_map, List.getLast?_range]

lemma join_paths {P Q : List Vertex} {a b c : Vertex}
    (hP : pathIn Set.univ a b P) (hQ : pathIn Set.univ b c Q) :
    pathIn Set.univ a c (P.dropLast ++ Q) := by
  have hpn : P ≠ [] := by intro he; simpa [he] using hP.2.1
  have hqn : Q ≠ [] := by intro he; simpa [he] using hQ.2.1
  have hpdec : P.dropLast ++ [b] = P := by
    simpa only [List.getLast_of_getLast?_eq_some hP.2.2.1] using
      List.dropLast_concat_getLast hpn
  obtain ⟨T, hT⟩ := List.head?_eq_some_iff.mp hQ.2.1
  have hcP : (P.dropLast ++ [b]).IsChain face := by
    rw [hpdec]
    exact (openWalk_iff_chain P).mp hP.1
  have hcQ : ([b] ++ T).IsChain face := by
    simpa only [List.singleton_append, ← hT] using (openWalk_iff_chain Q).mp hQ.1
  refine ⟨(openWalk_iff_chain _).mpr ?_, ?_, ?_, Set.subset_univ _⟩
  · simpa only [List.append_assoc, List.singleton_append, ← hT] using
      hcP.append_overlap hcQ (by simp)
  · have he := congrArg List.head? hpdec
    simpa only [List.head?_append, List.head?_singleton, hP.2.1, hQ.2.1] using he
  · simp only [List.getLast?_append, hQ.2.2.1, Option.some_or]

lemma extend_axis {P : List Vertex} {a b : Vertex}
    (hP : pathIn Set.univ a b P) (i : Fin 3) (d : ℤ) :
    pathIn Set.univ a (axisPoint b i d d.natAbs) (P ++ axisTail b i d) := by
  have hpn : P ≠ [] := by intro he; simpa [he] using hP.2.1
  have hpdec : P.dropLast ++ [b] = P := by
    simpa only [List.getLast_of_getLast?_eq_some hP.2.2.1] using
      List.dropLast_concat_getLast hpn
  have h := join_paths hP (axisPath b i d)
  have he : P.dropLast ++ b :: axisTail b i d = P ++ axisTail b i d := by
    rw [← List.singleton_append, ← List.append_assoc, hpdec]
  rwa [he] at h

lemma axisPoint_end (x : Vertex) (i : Fin 3) (d : ℤ) :
    axisPoint x i d d.natAbs = ofInt (fun j => intCoord x j + if j = i then d else 0) := by
  apply vertexEquiv.injective
  funext j
  change intCoord (axisPoint x i d d.natAbs) j = _
  rw [axisPoint_coord, Int.sign_mul_natAbs]
  rfl

lemma refine_path (x y : Vertex) : pathIn Set.univ x y (refine x y) := by
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  have he₀ : axisPoint x 0 (intCoord y 0 - intCoord x 0)
      (intCoord y 0 - intCoord x 0).natAbs = a := by
    rw [axisPoint_end]
    apply vertexEquiv.injective
    funext j
    change (intCoord x j + if j = 0 then _ else 0) = intCoord a j
    fin_cases j <;> simp [a, ofInt, intCoord] <;> omega
  have he₁ : axisPoint a 1 (intCoord y 1 - intCoord x 1)
      (intCoord y 1 - intCoord x 1).natAbs = b := by
    rw [axisPoint_end]
    apply vertexEquiv.injective
    funext j
    change (intCoord a j + if j = 1 then _ else 0) = intCoord b j
    fin_cases j <;> simp [a, b, ofInt, intCoord] <;> omega
  have he₂ : axisPoint b 2 (intCoord y 2 - intCoord x 2)
      (intCoord y 2 - intCoord x 2).natAbs = y := by
    rw [axisPoint_end]
    apply vertexEquiv.injective
    funext j
    change (intCoord b j + if j = 2 then _ else 0) = intCoord y j
    fin_cases j <;> simp [b, ofInt, intCoord] <;> omega
  have h₀ := axisPath x 0 (intCoord y 0 - intCoord x 0)
  rw [he₀] at h₀
  have h₁ := extend_axis h₀ 1 (intCoord y 1 - intCoord x 1)
  rw [he₁] at h₁
  have h₂ := extend_axis h₁ 2 (intCoord y 2 - intCoord x 2)
  rw [he₂] at h₂
  exact h₂

lemma segment_path (n : ℕ) (v : ℕ → Vertex) :
    pathIn Set.univ (v 0) (v n) (segment n v) := by
  induction n with
  | zero => simp [Routes.segment, pathIn, openWalk, cells]
  | succ n ih =>
    have hr := refine_path (v n) (v (n + 1))
    have hrn : refine (v n) (v (n + 1)) ≠ [] := by
      intro he
      simpa [he] using hr.2.1
    have hrdec : (refine (v n) (v (n + 1))).dropLast ++ [v (n + 1)] =
        refine (v n) (v (n + 1)) := by
      simpa only [List.getLast_of_getLast?_eq_some hr.2.2.1] using
        List.dropLast_concat_getLast hrn
    have he : segment (n + 1) v = (segment n v).dropLast ++ refine (v n) (v (n + 1)) := by
      simp only [Routes.segment, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.dropLast_append_of_ne_nil (by simp : [v n] ≠ []), List.dropLast_singleton,
        List.append_nil, List.append_assoc]
      rw [hrdec]
    rw [he]
    exact join_paths ih hr

lemma face_translate (t : Vertex) {x y : Vertex} (h : face x y) :
    face (translate t x) (translate t y) := by
  obtain ⟨i, hi, hr⟩ := h
  refine ⟨i, ?_, ?_⟩
  · change ((intCoord t i + intCoord x i) - (intCoord t i + intCoord y i)).natAbs = 1
    rw [show (intCoord t i + intCoord x i) - (intCoord t i + intCoord y i) =
      intCoord x i - intCoord y i by omega]
    exact hi
  · intro j hj
    change intCoord t j + intCoord x j = intCoord t j + intCoord y j
    exact congrArg (intCoord t j + ·) (hr j hj)

lemma translated_path {P : List Vertex} {a b : Vertex}
    (hP : pathIn Set.univ a b P) (t : Vertex) :
    pathIn Set.univ (translate t a) (translate t b) (P.map (translate t)) := by
  refine ⟨(openWalk_iff_chain _).mpr ?_, ?_, ?_, Set.subset_univ _⟩
  · exact List.isChain_map_of_isChain _ (fun _ _ h => face_translate t h)
      ((openWalk_iff_chain P).mp hP.1)
  · simp only [List.head?_map, hP.2.1, Option.map_some]
  · simp only [List.getLast?_map, hP.2.2.1, Option.map_some]

lemma perturb_endpoints (n : ℕ) (ω : Noise) (j : Fin 2) :
    perturb n ω j 0 = 0 ∧ perturb n ω j n = 0 := by
  simp [perturb, position]

lemma areaBase_end (H : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    areaBase H ω b (H / 64) = areaBase H ω (b + 1) 0 := by
  apply vertexEquiv.injective
  funext j
  change intCoord (areaBase H ω b (H / 64)) j = intCoord (areaBase H ω (b + 1) 0) j
  fin_cases b <;> fin_cases j <;>
    simp [areaBase, (perturb_endpoints _ _ _).1, (perturb_endpoints _ _ _).2,
      intCoord, ofInt] <;> omega

lemma areaSegment_path (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    pathIn Set.univ (anchor H x ω b) (anchor H x ω (b + 1))
      (areaSegment H x ω b) := by
  have h := translated_path (segment_path (H / 64) (areaBase H ω b)) (areaRoot H x ω)
  rw [areaBase_end] at h
  exact h

lemma areaSegment_mem_polygon (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4)
    {z : Vertex} (hz : z ∈ areaSegment H x ω b) :
    z ∈ polygon H x ω ∨ z = anchor H x ω (b + 1) := by
  have hp := areaSegment_path H x ω b
  have hn : areaSegment H x ω b ≠ [] := by intro he; simpa [he] using hp.2.1
  have he : (areaSegment H x ω b).dropLast ++ [anchor H x ω (b + 1)] =
      areaSegment H x ω b := by
    simpa only [List.getLast_of_getLast?_eq_some hp.2.2.1] using
      List.dropLast_concat_getLast hn
  have hz' : z ∈ (areaSegment H x ω b).dropLast ++ [anchor H x ω (b + 1)] := by
    simpa only [he] using hz
  rcases List.mem_append.mp hz' with hz' | hz'
  · left
    simp only [polygon, List.mem_flatMap]
    exact ⟨b, List.mem_finRange b, hz'⟩
  · exact Or.inr (List.mem_singleton.mp hz')

lemma initial_mem_dropLast {P : List Vertex} {a b : Vertex}
    (hh : P.head? = some a) (hl : P.getLast? = some b) (hab : a ≠ b) :
    a ∈ P.dropLast := by
  have hn : P ≠ [] := by intro he; simpa [he] using hh
  have he : P.dropLast ++ [b] = P := by
    simpa only [List.getLast_of_getLast?_eq_some hl] using List.dropLast_concat_getLast hn
  have ha : a ∈ P.dropLast ++ [b] := by
    rw [he]
    exact List.mem_of_head? hh
  rcases List.mem_append.mp ha with ha | ha
  · exact ha
  · exact False.elim (hab (List.mem_singleton.mp ha))

lemma areaBase_initial_ne (H : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    areaBase H ω b 0 ≠ areaBase H ω b 1 := by
  intro he
  have hcoord := congrArg (fun z => intCoord z 0) he
  fin_cases b <;> simp [areaBase, intCoord, ofInt] at hcoord <;> omega

lemma anchor_mem_polygon (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4)
    (hn : 0 < H / 64) : anchor H x ω b ∈ polygon H x ω := by
  have hp := refine_path (areaBase H ω b 0) (areaBase H ω b 1)
  have hmem := initial_mem_dropLast hp.2.1 hp.2.2.1 (areaBase_initial_ne H ω b)
  apply List.mem_flatMap.mpr
  refine ⟨b, List.mem_finRange b, ?_⟩
  simp only [areaSegment, ← List.map_dropLast, Routes.segment,
    List.dropLast_append_of_ne_nil (by simp : [areaBase H ω b (H / 64)] ≠ []),
    List.dropLast_singleton, List.append_nil]
  apply List.mem_map.mpr
  refine ⟨areaBase H ω b 0, ?_, rfl⟩
  apply List.mem_flatMap.mpr
  exact ⟨0, List.mem_range.mpr hn, hmem⟩

lemma areaSegment_subset_polygon (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4)
    (hn : 0 < H / 64) : cells (areaSegment H x ω b) ⊆ cells (polygon H x ω) := by
  intro z hz
  rcases areaSegment_mem_polygon H x ω b hz with hz | rfl
  · exact hz
  · exact anchor_mem_polygon H x ω (b + 1) hn

end SFLean.Full.Routes.Fix.Reuse.RTW076
