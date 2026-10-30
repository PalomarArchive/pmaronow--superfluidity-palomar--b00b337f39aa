module

-- Reused proof work from RTW075.
public import SFLean.Full.Routes.Fix.Reuse.RTW075.Paths

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.Routes.Fix.Reuse.RTW075
open SFLean.Full.Routes

theorem chain_replace_head {A R : List Vertex} {u : Vertex}
    (hA : (A ++ [u]).IsChain face) (hR : R.IsChain face) (hh : R.head? = some u) :
    (A ++ R).IsChain face := by
  apply hA.left_of_append.append hR
  intro x hx y hy
  have he : u = y := by simpa [hh] using hy
  subst y
  exact (List.isChain_append.mp hA).2.2 x hx u (by simp)

theorem chain_replace_last {R B : List Vertex} {v : Vertex}
    (hR : R.IsChain face) (hl : R.getLast? = some v) (hB : (v :: B).IsChain face) :
    (R ++ B).IsChain face := by
  apply hR.append hB.tail
  intro x hx y hy
  have he : v = x := by simpa [hl] using hx
  subst x
  exact hB.rel_head? hy

theorem path_merge {C : Set Vertex} {a b c : Vertex} {P Q : List Vertex}
    (hP : pathIn C a b P) (hQ : pathIn C b c Q) :
    pathIn C a c (P.dropLast ++ Q) := by
  have hp : P = P.dropLast ++ [b] := by
    obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.mp hP.2.2.1
    simp [hA]
  have hq : Q ≠ [] := by intro he; simpa [he] using hQ.2.1
  refine ⟨(openWalk_iff_chain _).mpr ?_, ?_, ?_, ?_⟩
  · apply chain_replace_head (u := b) _ ((openWalk_iff_chain _).mp hQ.1) hQ.2.1
    rw [← hp]
    exact (openWalk_iff_chain _).mp hP.1
  · have hh : (P.dropLast ++ Q).head? = P.head? := by
      cases he : P.dropLast with
      | nil =>
        have hp' : P = [b] := by simpa only [he, List.nil_append] using hp
        simpa only [List.nil_append, hp', List.head?_cons] using hQ.2.1
      | cons z Z =>
        have hp' : P = (z :: Z) ++ [b] := by simpa only [he] using hp
        simp only [hp', List.cons_append, List.head?_cons]
    exact hh.trans hP.2.1
  · simpa only [List.getLast?_append_of_ne_nil _ hq] using hQ.2.2.1
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hP.2.2.2 (List.mem_of_mem_dropLast hx)
    · exact hQ.2.2.2 hx

def axisPoint (x : Vertex) (i : Fin 3) (d : ℤ) (k : ℕ) : Vertex :=
  ofInt fun j => intCoord x j + if j = i then Int.sign d * (k : ℤ) else 0

theorem vertexEquiv_apply (x : Vertex) (i : Fin 3) : vertexEquiv x i = intCoord x i := rfl

theorem intCoord_ofInt (v : Fin 3 → ℤ) (i : Fin 3) : intCoord (ofInt v) i = v i := rfl

theorem axisPoint_coord (x : Vertex) (i j : Fin 3) (d : ℤ) (k : ℕ) :
    intCoord (axisPoint x i d k) j =
      intCoord x j + if j = i then Int.sign d * (k : ℤ) else 0 := rfl

theorem axisPoint_zero (x : Vertex) (i : Fin 3) (d : ℤ) : axisPoint x i d 0 = x := by
  apply vertexEquiv.injective
  funext j
  simp only [vertexEquiv_apply, axisPoint_coord, Nat.cast_zero, mul_zero, ite_self, add_zero]

theorem axisPoint_step (x : Vertex) (i : Fin 3) (d : ℤ) (hd : d ≠ 0) (k : ℕ) :
    face (axisPoint x i d k) (axisPoint x i d (k+1)) := by
  apply (face_dictionary _ _).mpr
  refine ⟨i, ?_, ?_⟩
  · simp only [vertexEquiv_apply, axisPoint_coord, ite_true]
    rcases lt_or_gt_of_ne hd with hn | hp
    · simp [Int.sign_eq_neg_one_of_neg hn]
    · simp [Int.sign_eq_one_of_pos hp]
  · intro j hj
    simp only [vertexEquiv_apply, axisPoint_coord, ite_eq_right hj]

theorem axisLine_eq (x : Vertex) (i : Fin 3) (d : ℤ) :
    x :: axisTail x i d = (List.range (d.natAbs+1)).map (axisPoint x i d) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, axisPoint_zero]
  simp [axisTail, axisPoint, Function.comp_def, List.map_flatMap]
  exact List.map_eq_flatMap.symm

theorem axisLine_path (x : Vertex) (i : Fin 3) (d : ℤ) :
    pathIn Set.univ x (ofInt fun j => intCoord x j + if j = i then d else 0)
      (x :: axisTail x i d) := by
  refine ⟨?_, rfl, ?_, Set.subset_univ _⟩
  · apply (openWalk_iff_chain _).mpr
    rw [axisLine_eq, List.isChain_map, List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_range] at hk
    simp only [List.getElem_range]
    apply axisPoint_step
    intro he
    simp [he] at hk
  · rw [axisLine_eq, List.getLast?_map, List.getLast?_range]
    simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      ite_false, Option.map_some]
    congr 1
    apply vertexEquiv.injective
    funext j
    simp only [vertexEquiv_apply, axisPoint_coord]
    change intCoord x j + (if j = i then Int.sign d * (d.natAbs : ℤ) else 0) =
      intCoord x j + (if j = i then d else 0)
    rw [Int.sign_mul_natAbs]

theorem path_append_tail {C : Set Vertex} {a b c : Vertex} {P Q : List Vertex}
    (hP : pathIn C a b P) (hQ : pathIn C b c Q) :
    pathIn C a c (P ++ Q.tail) := by
  have h := path_merge hP hQ
  obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.mp hP.2.2.1
  have hB : ∃ B, Q = b :: B := by
    cases Q with
    | nil => have hh := hQ.2.1; cases hh
    | cons q Q =>
      have he : q = b := Option.some.inj hQ.2.1
      exact ⟨Q, by rw [he]⟩
  obtain ⟨B, hB⟩ := hB
  simpa only [hA, hB, List.dropLast_concat, List.tail_cons, List.append_assoc,
    List.cons_append, List.nil_append] using h

theorem refine_path (x y : Vertex) : pathIn Set.univ x y (refine x y) := by
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  have ha : (ofInt fun j => intCoord x j + if j = 0 then intCoord y 0-intCoord x 0 else 0) = a := by
    apply vertexEquiv.injective
    funext j
    fin_cases j <;> simp [vertexEquiv_apply, intCoord_ofInt, a]
  have hb : (ofInt fun j => intCoord a j + if j = 1 then intCoord y 1-intCoord x 1 else 0) = b := by
    apply vertexEquiv.injective
    funext j
    fin_cases j <;> simp [vertexEquiv_apply, intCoord_ofInt, a, b]
  have hy : (ofInt fun j => intCoord b j + if j = 2 then intCoord y 2-intCoord x 2 else 0) = y := by
    apply vertexEquiv.injective
    funext j
    fin_cases j <;> simp [vertexEquiv_apply, intCoord_ofInt, b]
  have h0 := axisLine_path x 0 (intCoord y 0-intCoord x 0)
  have h1 := axisLine_path a 1 (intCoord y 1-intCoord x 1)
  have h2 := axisLine_path b 2 (intCoord y 2-intCoord x 2)
  rw [ha] at h0
  rw [hb] at h1
  rw [hy] at h2
  have h := path_append_tail (path_append_tail h0 h1) h2
  simpa only [refine, List.tail_cons, List.singleton_append, List.append_assoc, a, b] using h

theorem segment_path (n : ℕ) (v : ℕ → Vertex) :
    pathIn Set.univ (v 0) (v n) (segment n v) := by
  induction n with
  | zero => simp [SFLean.Full.Routes.segment, pathIn, openWalk, cells]
  | succ n ih =>
    have h := path_merge ih (refine_path (v n) (v (n+1)))
    have hr : (refine (v n) (v (n+1))).dropLast ++ [v (n+1)] =
        refine (v n) (v (n+1)) := by
      obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.mp (refine_path (v n) (v (n+1))).2.2.1
      simp only [hA, List.dropLast_concat]
    simpa only [SFLean.Full.Routes.segment, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.dropLast_concat, List.append_assoc, hr] using h

theorem face_translate (r x y : Vertex) (h : face x y) : face (translate r x) (translate r y) := by
  obtain ⟨i, hi, hj⟩ := (face_dictionary x y).mp h
  apply (face_dictionary _ _).mpr
  refine ⟨i, ?_, ?_⟩
  · change |(intCoord r i + intCoord x i) - (intCoord r i + intCoord y i)| = 1
    simpa only [add_sub_add_left_eq_sub, vertexEquiv_apply] using hi
  · intro j hji
    change intCoord r j + intCoord x j = intCoord r j + intCoord y j
    exact congrArg (intCoord r j + ·) (hj j hji)

theorem areaSegment_path (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    pathIn Set.univ (anchor H x ω b)
      (translate (areaRoot H x ω) (areaBase H ω b (H/64))) (areaSegment H x ω b) := by
  have h := segment_path (H/64) (areaBase H ω b)
  refine ⟨(openWalk_iff_chain _).mpr ?_, ?_, ?_, Set.subset_univ _⟩
  · apply List.isChain_map_of_isChain _ (fun a b h => face_translate _ a b h)
    exact (openWalk_iff_chain _).mp h.1
  · simp only [areaSegment, List.head?_map, h.2.1, Option.map_some, anchor]
  · simp only [areaSegment, List.getLast?_map, h.2.2.1, Option.map_some]

theorem areaBase_end (H : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    areaBase H ω b (H/64) = areaBase H ω (b+1) 0 := by
  apply vertexEquiv.injective
  funext j
  fin_cases b <;> fin_cases j <;>
    simp [vertexEquiv_apply, areaBase, intCoord_ofInt, perturb, position] <;> ring

theorem areaSegment_anchors (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    pathIn Set.univ (anchor H x ω b) (anchor H x ω (b+1)) (areaSegment H x ω b) := by
  have h := areaSegment_path H x ω b
  rw [areaBase_end] at h
  exact h

theorem anchor_next_ne (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4)
    (hn : 0 < H/64) : anchor H x ω b ≠ anchor H x ω (b+1) := by
  intro he
  have h := congrArg (fun z => intCoord z 0) he
  fin_cases b <;>
    simp [anchor, SFLean.Full.Routes.translate, intCoord_ofInt, areaBase, perturb, position] at h <;>
    omega

theorem head_mem_dropLast {P : List Vertex} {a b : Vertex}
    (hh : P.head? = some a) (hl : P.getLast? = some b) (hab : a ≠ b) : a ∈ P.dropLast := by
  obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.mp hl
  have hne : A ≠ [] := by
    rintro rfl
    have he : b = a := Option.some.inj (by
      simpa only [hA, List.nil_append, List.head?_cons] using hh)
    exact hab he.symm
  have ha : a ∈ A.head? := by
    rw [hA, List.head?_append_of_ne_nil _ hne] at hh
    simp only [hh, Option.mem_some_iff]
  simpa only [hA, List.dropLast_concat] using List.mem_of_mem_head? ha

theorem anchor_mem_polygon (H : ℕ) (x : Vertex) (ω : AreaSeed H) (hn : 0 < H/64)
    (b : Fin 4) : anchor H x ω b ∈ polygon H x ω := by
  have h := areaSegment_anchors H x ω b
  apply List.mem_flatMap.mpr
  refine ⟨b, List.mem_finRange b, ?_⟩
  exact head_mem_dropLast h.2.1 h.2.2.1 (anchor_next_ne H x ω b hn)

theorem segment_subset_polygon (H : ℕ) (x : Vertex) (ω : AreaSeed H) (hn : 0 < H/64)
    (b : Fin 4) : cells (areaSegment H x ω b) ⊆ cells (polygon H x ω) := by
  intro z hz
  have h := areaSegment_anchors H x ω b
  obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.mp h.2.2.1
  rw [hA] at hz
  rcases List.mem_append.mp hz with hz | hz
  · apply List.mem_flatMap.mpr
    refine ⟨b, List.mem_finRange b, ?_⟩
    simpa only [hA, List.dropLast_concat] using hz
  · have he : z = anchor H x ω (b+1) := List.mem_singleton.mp hz
    rw [he]
    exact anchor_mem_polygon H x ω hn (b+1)

theorem mem_metComponents_of_mem {B : Set Vertex} {P : List Vertex} {z : Vertex}
    (hz : z ∈ P) (hb : z ∈ B) : component 1 B z ∈ metComponents B P := by
  simp only [metComponents, List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨z, ⟨hz, by simpa using hb⟩, rfl⟩


end SFLean.Full.Routes.Fix.Reuse.RTW075
