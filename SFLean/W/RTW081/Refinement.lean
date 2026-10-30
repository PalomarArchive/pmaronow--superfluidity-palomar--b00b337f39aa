module

public import SFLean.W.RTW081.Splices

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW081

theorem coordinate_apply (x : Vertex) (i : Fin 3) : coordinateEquiv x i = intCoord x i := rfl

theorem intCoord_ofInt (f : Fin 3 → ℤ) (i : Fin 3) : intCoord (ofInt f) i = f i := rfl

def arcData (a b : Vertex) (W : List Vertex) : Prop :=
  W.IsChain face ∧ W.head? = some a ∧ W.getLast? = some b

theorem arc_glue {a b c : Vertex} {R T : List Vertex}
    (hR : arcData a b R) (hT : arcData b c T) : arcData a c (R.dropLast ++ T) := by
  have hRne : R ≠ [] := by intro he; have hh := hR.2.1; simp [he] at hh
  have hTne : T ≠ [] := by intro he; have hh := hT.2.1; simp [he] at hh
  have hsplit : R.dropLast ++ [b] = R := List.dropLast_append_getLast? b hR.2.2
  have hp := List.isChain_append.mp (show (R.dropLast ++ [b]).IsChain face by rw [hsplit]; exact hR.1)
  refine ⟨hp.1.append hT.1 ?_, ?_, ?_⟩
  · intro x hx y hy
    have he : b = y := by simpa only [hT.2.1, Option.mem_some_iff] using hy
    subst y
    exact hp.2.2 x hx b (by simp)
  · cases R with
    | nil => contradiction
    | cons x L =>
      cases L with
      | nil =>
        have hx : x = b := Option.some.inj hR.2.2
        have hxa : x = a := Option.some.inj hR.2.1
        have hab : a = b := hxa.symm.trans hx
        simpa only [List.dropLast_singleton, List.nil_append, hab] using hT.2.1
      | cons y L => simpa using hR.2.1
  · simp only [List.getLast?_append, hT.2.2, Option.some_or]

theorem arc_glue_tail {a b c : Vertex} {R T : List Vertex}
    (hR : arcData a b R) (hT : arcData b c T) : arcData a c (R ++ T.tail) := by
  have he : R.dropLast ++ T = R ++ T.tail := by
    obtain ⟨L, rfl⟩ := List.head?_eq_some_iff.mp hT.2.1
    change R.dropLast ++ b :: L = R ++ L
    calc
      _ = (R.dropLast ++ [b]) ++ L := by simp only [List.append_assoc, List.singleton_append]
      _ = _ := by rw [List.dropLast_append_getLast? b hR.2.2]
  rw [← he]
  exact arc_glue hR hT

def axisPoint (x : Vertex) (i : Fin 3) (d : ℤ) (k : ℕ) : Vertex :=
  ofInt fun j => intCoord x j + if j = i then Int.sign d * (k : ℤ) else 0

def axisLine (x : Vertex) (i : Fin 3) (d : ℤ) : List Vertex := [x] ++ axisTail x i d

theorem axisPoint_zero (x : Vertex) (i : Fin 3) (d : ℤ) : axisPoint x i d 0 = x := by
  apply coordinateEquiv.injective
  funext j
  simp [coordinate_apply, axisPoint, intCoord_ofInt]

theorem axisLine_eq (x : Vertex) (i : Fin 3) (d : ℤ) :
    axisLine x i d = (List.range (d.natAbs+1)).map (axisPoint x i d) := by
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, axisPoint_zero, axisLine,
    List.singleton_append, axisTail]
  simp only [List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap, List.map_map,
    Function.comp_def, axisPoint, Nat.cast_succ]

theorem axisPoint_step (x : Vertex) (i : Fin 3) {d : ℤ} (hd : d ≠ 0) (k : ℕ) :
    face (axisPoint x i d k) (axisPoint x i d (k+1)) := by
  apply (face_dictionary _ _).mpr
  refine ⟨i, ?_, ?_⟩
  · simp only [coordinate_apply, axisPoint, intCoord_ofInt, if_pos rfl]
    have he : (intCoord x i + Int.sign d * (k : ℤ)) -
      (intCoord x i + Int.sign d * ((k+1 : ℕ) : ℤ)) = -Int.sign d := by push_cast; ring
    change |(intCoord x i + Int.sign d * (k : ℤ)) -
      (intCoord x i + Int.sign d * ((k+1 : ℕ) : ℤ))| = 1
    rw [he, abs_neg]
    rcases lt_or_gt_of_ne hd with hd | hd <;> simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, hd]
  · intro j hj
    simp [coordinate_apply, axisPoint, intCoord_ofInt, hj]

theorem axisLine_spec (x : Vertex) (i : Fin 3) (d : ℤ) :
    arcData x (ofInt fun j => intCoord x j + if j = i then d else 0) (axisLine x i d) := by
  rw [axisLine_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_map, List.getElem_range]
    exact axisPoint_step x i (by intro he; simp [he] at hk) k
  · simp [List.range_succ_eq_map, axisPoint_zero]
  · have he : axisPoint x i d d.natAbs =
        (ofInt fun j => intCoord x j + if j = i then d else 0) := by
      apply coordinateEquiv.injective
      funext j
      simp only [coordinate_apply, axisPoint, intCoord_ofInt, Int.sign_mul_natAbs]
    simp only [List.getLast?_map, List.getLast?_range, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, if_false, Nat.add_sub_cancel, Option.map_some, he]

theorem refine_spec (x y : Vertex) : arcData x y (refine x y) := by
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  have h0 : arcData x a (axisLine x 0 (intCoord y 0-intCoord x 0)) := by
    convert axisLine_spec x 0 (intCoord y 0-intCoord x 0) using 1
    apply coordinateEquiv.injective
    funext i
    simp only [coordinate_apply]
    fin_cases i <;> simp [a, intCoord_ofInt]
  have h1 : arcData a b (axisLine a 1 (intCoord y 1-intCoord x 1)) := by
    convert axisLine_spec a 1 (intCoord y 1-intCoord x 1) using 1
    apply coordinateEquiv.injective
    funext i
    simp only [coordinate_apply]
    fin_cases i <;> simp [a, b, intCoord_ofInt]
  have h2 : arcData b y (axisLine b 2 (intCoord y 2-intCoord x 2)) := by
    convert axisLine_spec b 2 (intCoord y 2-intCoord x 2) using 1
    apply coordinateEquiv.injective
    funext i
    simp only [coordinate_apply]
    fin_cases i <;> simp [a, b, intCoord_ofInt]
  simpa only [axisLine, List.tail_append_of_ne_nil (by simp : [a] ≠ []),
    List.tail_append_of_ne_nil (by simp : [b] ≠ []), List.tail_cons, List.nil_append,
    List.append_assoc, refine, a, b] using arc_glue_tail (arc_glue_tail h0 h1) h2

theorem segment_succ (n : ℕ) (f : ℕ → Vertex) :
    segment (n+1) f = (refine (f 0) (f 1)).dropLast ++ segment n (fun s => f (s+1)) := by
  simp only [Routes.segment, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
    List.append_assoc, Function.comp_apply, Nat.zero_add]

theorem segment_spec (n : ℕ) (f : ℕ → Vertex) : arcData (f 0) (f n) (segment n f) := by
  induction n generalizing f with
  | zero => simp [Routes.segment, arcData]
  | succ n ih =>
    rw [segment_succ]
    exact arc_glue (refine_spec (f 0) (f 1)) (ih (fun s => f (s+1)))

end SFLean.Full.W.RTW081
