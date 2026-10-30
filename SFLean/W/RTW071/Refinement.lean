module

public import SFLean.W.RTW071.Walks

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW071

theorem intCoord_ofInt (x : Fin 3 → ℤ) (i : Fin 3) : intCoord (ofInt x) i = x i := rfl

theorem pathIn_join {C : Set Vertex} {a b c : Vertex} {P Q : List Vertex}
    (hP : pathIn C a b P) (hQ : pathIn C b c Q) : pathIn C a c (P.dropLast ++ Q) := by
  obtain ⟨P', heP⟩ := List.getLast?_eq_some_iff.mp hP.2.2.1
  obtain ⟨Q', heQ⟩ := List.head?_eq_some_iff.mp hQ.2.1
  subst P Q
  simp only [List.dropLast_concat]
  have hPc := (openWalk_iff_isChain _).mp hP.1
  have hQc := (openWalk_iff_isChain _).mp hQ.1
  refine ⟨(openWalk_iff_isChain _).mpr ?_, ?_, ?_, ?_⟩
  · simpa only [List.singleton_append, List.append_assoc] using
      hPc.append_overlap hQc (by simp)
  · simpa only [List.head?_append, List.head?_cons, List.head?_singleton] using hP.2.1
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact hQ.2.2.1
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hP.2.2.2 (List.mem_append_left _ hz)
    · exact hQ.2.2.2 hz

theorem pathIn_join_tail {C : Set Vertex} {a b c : Vertex} {P Q : List Vertex}
    (hP : pathIn C a b P) (hQ : pathIn C b c Q) : pathIn C a c (P ++ Q.tail) := by
  have h := pathIn_join hP hQ
  obtain ⟨P', heP⟩ := List.getLast?_eq_some_iff.mp hP.2.2.1
  obtain ⟨Q', heQ⟩ := List.head?_eq_some_iff.mp hQ.2.1
  simpa only [heP, heQ, List.dropLast_concat, List.tail_cons, List.append_assoc,
    List.singleton_append] using h

def axisVertex (x : Vertex) (i : Fin 3) (d : ℤ) (k : ℕ) : Vertex :=
  ofInt fun j => intCoord x j + if j = i then Int.sign d * (k : ℤ) else 0

def axisEnd (x : Vertex) (i : Fin 3) (d : ℤ) : Vertex :=
  ofInt fun j => intCoord x j + if j = i then d else 0

def axisArc (x : Vertex) (i : Fin 3) (d : ℤ) : List Vertex :=
  (List.range (d.natAbs+1)).map (axisVertex x i d)

theorem axisVertex_zero (x : Vertex) (i : Fin 3) (d : ℤ) : axisVertex x i d 0 = x := by
  apply toLattice_injective
  funext j
  simp [axisVertex, toLattice, intCoord_ofInt]

theorem axisArc_eq (x : Vertex) (i : Fin 3) (d : ℤ) :
    axisArc x i d = x :: axisTail x i d := by
  simp only [axisArc, List.range_succ_eq_map, List.map_cons, axisVertex_zero, List.map_map]
  congr 1
  unfold axisTail
  rw [bind_pure_comp]
  change (List.range d.natAbs).map (axisVertex x i d ∘ Nat.succ) =
    ((List.range d.natAbs).map (fun k : ℕ => (k : ℤ))).map
      (fun k => ofInt fun j => intCoord x j + if j = i then Int.sign d * (k+1) else 0)
  rw [List.map_map]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, axisVertex, Nat.cast_succ]

theorem axisArc_path (x : Vertex) (i : Fin 3) (d : ℤ) :
    pathIn Set.univ x (axisEnd x i d) (axisArc x i d) := by
  refine ⟨(openWalk_iff_isChain _).mpr ?_, ?_, ?_, fun _ _ => Set.mem_univ _⟩
  · rw [List.isChain_iff_getElem]
    intro k hk
    simp only [axisArc, List.length_map, List.length_range] at hk
    have hd : d ≠ 0 := by intro he; simp [he] at hk
    simp only [axisArc, List.getElem_map, List.getElem_range]
    apply (integer_face _ _).mpr
    refine ⟨i, ?_, ?_⟩
    · simp only [axisVertex, toLattice, intCoord_ofInt, if_pos rfl, ite_true]
      have hs : |Int.sign d| = (1 : ℤ) := by
        rw [Int.abs_eq_natAbs, Int.natAbs_sign_of_ne_zero hd]
        rfl
      rw [Nat.cast_add, Nat.cast_one]
      have he : (intCoord x i + Int.sign d * (k : ℤ)) -
          (intCoord x i + Int.sign d * ((k : ℤ)+1)) = -Int.sign d := by ring
      rw [he, abs_neg, hs]
    · intro j hji
      simp [axisVertex, toLattice, intCoord_ofInt, hji]
  · rw [axisArc_eq]
    rfl
  · have he : axisVertex x i d d.natAbs = axisEnd x i d := by
      apply toLattice_injective
      funext j
      simp only [axisVertex, axisEnd, toLattice, intCoord_ofInt, Int.sign_mul_natAbs]
    simp [axisArc, List.getLast?_map, List.getLast?_range, he]

theorem refine_path (x y : Vertex) : pathIn Set.univ x y (refine x y) := by
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  have h0 : axisEnd x 0 (intCoord y 0-intCoord x 0) = a := by
    apply toLattice_injective
    funext j
    fin_cases j <;> simp [axisEnd, toLattice, intCoord_ofInt, a]
  have h1 : axisEnd a 1 (intCoord y 1-intCoord x 1) = b := by
    apply toLattice_injective
    funext j
    fin_cases j <;> simp [axisEnd, toLattice, intCoord_ofInt, a, b]
  have h2 : axisEnd b 2 (intCoord y 2-intCoord x 2) = y := by
    apply toLattice_injective
    funext j
    fin_cases j <;> simp [axisEnd, toLattice, intCoord_ofInt, a, b]
  have hp0 := axisArc_path x 0 (intCoord y 0-intCoord x 0)
  have hp1 := axisArc_path a 1 (intCoord y 1-intCoord x 1)
  have hp2 := axisArc_path b 2 (intCoord y 2-intCoord x 2)
  rw [h0] at hp0
  rw [h1] at hp1
  rw [h2] at hp2
  have h := pathIn_join_tail (pathIn_join_tail hp0 hp1) hp2
  simpa only [axisArc_eq, List.tail_cons, List.cons_append, refine, a, b,
    List.singleton_append, List.nil_append] using h

theorem segment_path (n : ℕ) (b : ℕ → Vertex) :
    pathIn Set.univ (b 0) (b n) (segment n b) := by
  induction n with
  | zero =>
    exact ⟨fun i hi => by simp [Routes.segment] at hi, rfl, rfl, fun _ _ => Set.mem_univ _⟩
  | succ n ih =>
    have hr := refine_path (b n) (b (n+1))
    have he : (refine (b n) (b (n+1))).dropLast ++ [b (n+1)] =
        refine (b n) (b (n+1)) := by
      obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hr.2.2.1
      rw [hl]
      simp only [List.dropLast_concat]
    have hs : segment (n+1) b = (segment n b).dropLast ++ refine (b n) (b (n+1)) := by
      simp only [Routes.segment, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.dropLast_concat, List.append_assoc]
      rw [he]
    rw [hs]
    exact pathIn_join ih hr

end SFLean.Full.W.RTW071
