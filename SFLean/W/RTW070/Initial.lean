module

public import SFLean.W.RTW070.Winding

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW070
open SFLean.Full.Routes

def axisAt (x : Vertex) (i : Fin 3) (d : ℤ) (k : ℕ) : Vertex :=
  ofInt fun j => intCoord x j + if j = i then Int.sign d * (k : ℤ) else 0

def axisWalk (x : Vertex) (i : Fin 3) (d : ℤ) : List Vertex :=
  (List.range (d.natAbs+1)).map (axisAt x i d)

theorem axisAt_zero (x : Vertex) (i : Fin 3) (d : ℤ) : axisAt x i d 0 = x := by
  apply congrArg Cell.mk
  funext j
  change (intCoord x j + if j = i then Int.sign d * (0 : ℤ) else 0) = intCoord x j
  simp

theorem axisWalk_eq (x : Vertex) (i : Fin 3) (d : ℤ) :
    axisWalk x i d = [x] ++ axisTail x i d := by
  simp only [axisWalk, List.range_succ_eq_map, List.map_cons, axisAt_zero, List.map_map,
    List.singleton_append, axisTail, bind_pure_comp, List.map_map]
  simp only [Function.comp_def, axisAt, Nat.cast_succ]
  change _ = x :: (((List.range d.natAbs).map (fun n : ℕ => (n : ℤ))).map
    (fun k : ℤ => ofInt fun j => intCoord x j + if j = i then d.sign * (k+1) else 0))
  rw [List.map_map]
  rfl

theorem axisWalk_open (x : Vertex) (i : Fin 3) (d : ℤ) : openWalk (axisWalk x i d) := by
  rw [openWalk_iff_isChain, List.isChain_iff_getElem]
  simp only [axisWalk, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  intro k hk
  have hd : d ≠ 0 := by intro hd; subst d; simp at hk
  refine ⟨i, ?_, ?_⟩
  · simp only [coordDist, axisAt, ofInt, ite_true]
    change (intCoord x i + d.sign * (k : ℤ) -
      (intCoord x i + d.sign * ((k+1 : ℕ) : ℤ))).natAbs = 1
    have he : intCoord x i + d.sign * (k : ℤ) -
        (intCoord x i + d.sign * ((k+1 : ℕ) : ℤ)) = -d.sign := by
      push_cast
      ring
    rw [he, Int.natAbs_neg, Int.natAbs_sign_of_ne_zero hd]
  · intro j hji
    change intCoord x j + (if j = i then d.sign * (k : ℤ) else 0) =
      intCoord x j + (if j = i then d.sign * ((k+1 : ℕ) : ℤ) else 0)
    simp only [ite_eq_right hji]

theorem axisWalk_head (x : Vertex) (i : Fin 3) (d : ℤ) :
    (axisWalk x i d).head? = some x := by
  simp [axisWalk_eq]

theorem axisWalk_last (x : Vertex) (i : Fin 3) (d : ℤ) :
    (axisWalk x i d).getLast? = some
      (ofInt fun j => intCoord x j + if j = i then d else 0) := by
  simp only [axisWalk, List.getLast?_map, List.getLast?_range,
    Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_eq_right (not_false),
    Nat.add_sub_cancel, Option.map_some]
  congr 1
  apply congrArg Cell.mk
  funext j
  change (intCoord x j + if j = i then d.sign * (d.natAbs : ℤ) else 0) =
    intCoord x j + if j = i then d else 0
  rw [Int.sign_mul_natAbs]

theorem axisWalk_last_to (x y : Vertex) (i : Fin 3)
    (hrest : ∀ j, j ≠ i → intCoord x j = intCoord y j) :
    (axisWalk x i (intCoord y i-intCoord x i)).getLast? = some y := by
  rw [axisWalk_last]
  congr 1
  apply congrArg Cell.mk
  funext j
  change (intCoord x j + if j = i then intCoord y i-intCoord x i else 0) = intCoord y j
  by_cases hj : j = i
  · subst j; simp
  · simpa only [ite_eq_right hj, add_zero] using hrest j hj

theorem join_walk (U : List Vertex) (x : Vertex) (T : List Vertex)
    (hU : openWalk U) (hT : openWalk (x :: T)) (hx : U.getLast? = some x) :
    openWalk (U ++ T) ∧ (U ++ T).head? = U.head? ∧
    (U ++ T).getLast? = (x :: T).getLast? := by
  have hcU := (openWalk_iff_isChain U).mp hU
  have hcT := (openWalk_iff_isChain (x :: T)).mp hT
  refine ⟨(openWalk_iff_isChain _).mpr (hcU.append hcT.tail ?_), ?_, ?_⟩
  · intro a ha b hb
    have hax : x = a := by simpa only [hx, Option.mem_some_iff] using ha
    subst a
    exact hcT.rel_head? hb
  · cases U with
    | nil => simp at hx
    | cons a U => rfl
  · cases T with
    | nil => simpa using hx
    | cons a T => exact List.getLast?_append_of_ne_nil U (by simp)

theorem refine_correct (x y : Vertex) :
    openWalk (refine x y) ∧ (refine x y).head? = some x ∧
      (refine x y).getLast? = some y := by
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  have hxa : (axisWalk x 0 (intCoord y 0-intCoord x 0)).getLast? = some a := by
    apply axisWalk_last_to x a 0
    intro j hj
    fin_cases j <;> simp_all [a, ofInt, intCoord] <;> rfl
  have hab : (axisWalk a 1 (intCoord y 1-intCoord x 1)).getLast? = some b := by
    apply axisWalk_last_to a b 1
    intro j hj
    fin_cases j <;> simp_all [a, b, ofInt, intCoord] <;> rfl
  have hby : (axisWalk b 2 (intCoord y 2-intCoord x 2)).getLast? = some y := by
    apply axisWalk_last_to b y 2
    intro j hj
    fin_cases j <;> simp_all [a, b, ofInt, intCoord] <;> rfl
  have hU := axisWalk_open x 0 (intCoord y 0-intCoord x 0)
  have hV := axisWalk_open a 1 (intCoord y 1-intCoord x 1)
  have hT := axisWalk_open b 2 (intCoord y 2-intCoord x 2)
  simp only [axisWalk_eq, List.singleton_append] at hxa hab hby hU hV hT
  obtain ⟨hUV, hUVh, hUVt⟩ := join_walk _ a _ hU hV hxa
  obtain ⟨hUVT, hUVTh, hUVTt⟩ := join_walk _ b _ hUV hT (hUVt.trans hab)
  refine ⟨hUVT, ?_, hUVTt.trans hby⟩
  exact hUVTh.trans (hUVh.trans rfl)

theorem join_dropLast (U V : List Vertex) {x : Vertex}
    (hU : openWalk U) (hV : openWalk V) (hUl : U.getLast? = some x)
    (hVh : V.head? = some x) :
    openWalk (U.dropLast ++ V) ∧ (U.dropLast ++ V).head? = U.head? ∧
      (U.dropLast ++ V).getLast? = V.getLast? := by
  obtain ⟨T, rfl⟩ := List.head?_eq_some_iff.mp hVh
  have he := List.dropLast_append_getLast? x hUl
  have hm : U.dropLast ++ (x :: T) = U ++ T := by
    rw [← List.singleton_append, ← List.append_assoc, he]
  rw [hm]
  exact join_walk U x T hU hV hUl

theorem segment_succ (n : ℕ) (b : ℕ → Vertex) :
    segment (n+1) b = (refine (b 0) (b 1)).dropLast ++
      segment n (fun s => b (s+1)) := by
  simp only [SFLean.Full.Routes.segment, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
    List.append_assoc]

theorem segment_correct (n : ℕ) (b : ℕ → Vertex) :
    openWalk (segment n b) ∧ (segment n b).head? = some (b 0) ∧
      (segment n b).getLast? = some (b n) := by
  induction n generalizing b with
  | zero => simp [SFLean.Full.Routes.segment, openWalk]
  | succ n ih =>
    obtain ⟨hw, hh, ht⟩ := ih (fun s => b (s+1))
    obtain ⟨hrw, hrh, hrt⟩ := refine_correct (b 0) (b 1)
    obtain ⟨hnew, hnewh, hnewt⟩ := join_dropLast _ _ hrw hw hrt hh
    rw [segment_succ]
    exact ⟨hnew, hnewh.trans hrh, hnewt.trans ht⟩

theorem winding_base_end (K : ℕ) (ω : WindingSeed K) :
    windingBase K ω K = periodEnd K (windingBase K ω 0) := by
  apply congrArg Cell.mk
  funext i
  fin_cases i <;> simp [windingBase, periodEnd, position, intCoord, ofInt]

theorem winding_lift_endpoints : WindingLiftEndpointsStatement := by
  intro K _ ω
  obtain ⟨hw, hh, ht⟩ := segment_correct K (windingBase K ω)
  exact ⟨hw, hh, ht.trans (congrArg some (winding_base_end K ω))⟩

theorem windingDetourTermination_of_lifts
    (hshell : ShellPathStatement) (hsmall : SmallLiftStatement)
    (hfield : LiftFieldComponentStatement) : WindingDetourTerminationStatement :=
  windingDetourTermination_of_geometry hshell hsmall hfield winding_lift_endpoints

end SFLean.Full.W.RTW070
