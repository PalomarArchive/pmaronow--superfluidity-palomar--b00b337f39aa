module

public import SFLean.Full.Routes.DonorProofs
public import Mathlib.Data.List.Nodup

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RTW046

open SFLean.Full.Routes

@[simp] lemma intCoord_ofInt (v : Fin 3 → ℤ) (i : Fin 3) :
    intCoord (ofInt v) i = v i := rfl

lemma axisTail_eq (x : Vertex) (i : Fin 3) (d : ℤ) :
    axisTail x i d = (List.range d.natAbs).map (fun k : ℕ =>
      ofInt fun j => intCoord x j + if j = i then Int.sign d * ((k:ℤ)+1) else 0) := by
  simp only [axisTail, List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap]
  simp only [List.map_map, Function.comp_def]

lemma axisTail_info (x : Vertex) (i : Fin 3) (d : ℤ) {z : Vertex}
    (hz : z ∈ axisTail x i d) :
    intCoord z i ≠ intCoord x i ∧
    min (intCoord x i) (intCoord x i + d) ≤ intCoord z i ∧
    intCoord z i ≤ max (intCoord x i) (intCoord x i + d) ∧
    (∀ j, j ≠ i → intCoord z j = intCoord x j) := by
  rw [axisTail_eq] at hz
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
  have hk' := List.mem_range.mp hk
  simp only [intCoord_ofInt, ite_true]
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · have habs := Int.natCast_natAbs d
    rw [abs_of_neg hd] at habs
    simp only [Int.sign_eq_neg_one_of_neg hd, neg_one_mul]
    exact ⟨by omega, le_trans (min_le_right _ _) (by omega),
      le_trans (by omega) (le_max_left _ _), fun j hj => by simp [hj]⟩
  · simp at hk'
  · have habs := Int.natCast_natAbs d
    rw [abs_of_pos hd] at habs
    simp only [Int.sign_eq_one_of_pos hd, one_mul]
    exact ⟨by omega, le_trans (min_le_left _ _) (by omega),
      le_trans (by omega) (le_max_right _ _), fun j hj => by simp [hj]⟩

lemma axisTail_nodup (x : Vertex) (i : Fin 3) (d : ℤ) :
    (axisTail x i d).Nodup := by
  rw [axisTail_eq]
  by_cases hd : d = 0
  · simp [hd]
  · apply List.Nodup.map _ List.nodup_range
    intro k l h
    have hi := congrArg (fun z : Vertex => intCoord z i) h
    simp only [intCoord_ofInt, ite_true, add_left_cancel_iff] at hi
    have hsg : Int.sign d ≠ 0 := fun hh => hd (Int.eq_zero_of_sign_eq_zero hh)
    exact_mod_cast (add_right_cancel (mul_left_cancel₀ hsg hi))

lemma refine_nodup (x y : Vertex) : (refine x y).Nodup := by
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  let A := axisTail x 0 (intCoord y 0-intCoord x 0)
  let B := axisTail a 1 (intCoord y 1-intCoord x 1)
  let C := axisTail b 2 (intCoord y 2-intCoord x 2)
  change ([x] ++ A ++ B ++ C).Nodup
  rw [List.nodup_append', List.nodup_append', List.nodup_append']
  refine ⟨⟨⟨by simp, axisTail_nodup _ _ _, ?_⟩, axisTail_nodup _ _ _, ?_⟩,
    axisTail_nodup _ _ _, ?_⟩
  · rw [List.disjoint_left]
    intro z hz hA
    have h := (axisTail_info _ _ _ hA).1
    exact h (congrArg (fun v => intCoord v 0) (List.mem_singleton.mp hz))
  · rw [List.disjoint_left]
    intro z hz hB
    have h := (axisTail_info _ _ _ hB).1
    have hz1 : intCoord z 1 = intCoord x 1 := by
      rcases List.mem_append.mp hz with hz | hz
      · exact congrArg (fun v => intCoord v 1) (List.mem_singleton.mp hz)
      · exact (axisTail_info _ _ _ hz).2.2.2 1 (by decide)
    exact h (by simpa [a] using hz1)
  · rw [List.disjoint_left]
    intro z hz hC
    have h := (axisTail_info _ _ _ hC).1
    have hz2 : intCoord z 2 = intCoord x 2 := by
      rcases List.mem_append.mp hz with hz | hz
      · rcases List.mem_append.mp hz with hz | hz
        · exact congrArg (fun v => intCoord v 2) (List.mem_singleton.mp hz)
        · exact (axisTail_info _ _ _ hz).2.2.2 2 (by decide)
      · simpa [a] using (axisTail_info _ _ _ hz).2.2.2 2 (by decide)
    exact h (by simpa [b] using hz2)

lemma vertex_ext {x y : Vertex} (h : ∀ i, intCoord x i = intCoord y i) : x = y := by
  cases x
  cases y
  congr 1
  funext i
  exact h i

lemma axisTail_last (x : Vertex) (i : Fin 3) (d : ℤ) (hd : d ≠ 0) :
    (axisTail x i d).getLast? = some
      (ofInt fun j => intCoord x j + if j = i then d else 0) := by
  have hn : d.natAbs ≠ 0 := by omega
  have hn' : ((d.natAbs-1:ℕ):ℤ)+1 = d.natAbs := by omega
  rw [axisTail_eq, List.getLast?_map, List.getLast?_range, ite_eq_right hn]
  simp only [Option.map_some, hn', Int.sign_mul_natAbs]

lemma append_axis_last (L : List Vertex) (x : Vertex) (i : Fin 3) (d : ℤ)
    (hL : L.getLast? = some x) :
    (L ++ axisTail x i d).getLast? = some
      (ofInt fun j => intCoord x j + if j = i then d else 0) := by
  by_cases hd : d = 0
  · subst d
    simp only [axisTail_eq, Int.natAbs_zero, List.range_zero, List.map_nil,
      List.append_nil, hL]
    congr 1
    apply vertex_ext
    intro j
    simp
  · rw [List.getLast?_append, axisTail_last _ _ _ hd]
    rfl

lemma refine_last (x y : Vertex) : (refine x y).getLast? = some y := by
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  have h0 : ([x] ++ axisTail x 0 (intCoord y 0-intCoord x 0)).getLast? = some a := by
    rw [append_axis_last _ _ _ _ (by rfl)]
    congr 1
    apply vertex_ext
    intro i
    fin_cases i <;> simp [a]
  have h1 : ([x] ++ axisTail x 0 (intCoord y 0-intCoord x 0) ++
      axisTail a 1 (intCoord y 1-intCoord x 1)).getLast? = some b := by
    rw [append_axis_last _ _ _ _ h0]
    congr 1
    apply vertex_ext
    intro i
    fin_cases i <;> simp [a, b]
  change (_ ++ axisTail b 2 (intCoord y 2-intCoord x 2)).getLast? = some y
  rw [append_axis_last _ _ _ _ h1]
  congr 1
  apply vertex_ext
  intro i
  fin_cases i <;> simp [b]

lemma refine_endpoint_not_mem (x y : Vertex) : y ∉ (refine x y).dropLast := by
  have heq := List.dropLast_append_getLast? y (refine_last x y)
  have hn := refine_nodup x y
  rw [← heq, List.nodup_append] at hn
  exact fun h => hn.2.2 y h y (by simp) rfl

lemma refine_bounds (x y : Vertex) {z : Vertex} (hz : z ∈ refine x y) (i : Fin 3) :
    min (intCoord x i) (intCoord y i) ≤ intCoord z i ∧
    intCoord z i ≤ max (intCoord x i) (intCoord y i) := by
  simp only [refine, List.mem_append, List.mem_singleton] at hz
  rcases hz with ((rfl | h) | h) | h
  · exact ⟨min_le_left _ _, le_max_left _ _⟩
  · have hi := axisTail_info _ _ _ h
    by_cases he : i = 0
    · subst i
      simpa only [add_sub_cancel] using (And.intro hi.2.1 hi.2.2.1)
    · rw [hi.2.2.2 i he]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
  · have hi := axisTail_info _ _ _ h
    have h0 := hi.2.2.2 0 (by decide)
    have h2 := hi.2.2.2 2 (by decide)
    fin_cases i <;> simp_all
  · have hi := axisTail_info _ _ _ h
    have h0 := hi.2.2.2 0 (by decide)
    have h1 := hi.2.2.2 1 (by decide)
    fin_cases i <;> simp_all

lemma refine_levels (x y : Vertex) (hxy : |intCoord y 0-intCoord x 0| = 1)
    {z : Vertex} (hz : z ∈ refine x y) : z = x ∨ intCoord z 0 = intCoord y 0 := by
  simp only [refine, List.mem_append, List.mem_singleton] at hz
  rcases hz with ((rfl | h) | h) | h
  · exact Or.inl rfl
  · have hi := axisTail_info _ _ _ h
    right
    have hlo := hi.2.1
    have hhi := hi.2.2.1
    have hne := hi.1
    rcases le_total (intCoord x 0) (intCoord y 0) with hxy' | hxy'
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy')] at hxy
      omega
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy')] at hxy
      omega
  · right
    simpa using (axisTail_info _ _ _ h).2.2.2 0 (by decide)
  · right
    simpa using (axisTail_info _ _ _ h).2.2.2 0 (by decide)

end SFLean.Full.W.RTW046
