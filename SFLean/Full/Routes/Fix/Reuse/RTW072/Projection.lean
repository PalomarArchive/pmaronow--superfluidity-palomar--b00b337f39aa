module

-- Reused proof work from RTW072.
public import SFLean.Full.Routes.Fix.Reuse.RTW072.Walks
public import SFLean.Full.Routes.Splits

@[expose] public section

namespace SFLean.Full.Routes.Fix.Reuse.RTW072

open SFLean.Full.Routes

theorem coordDist_symm {K : ℕ} (x y : Cell K) (i : Fin 3) :
    coordDist x y i = coordDist y x i := by
  cases K with
  | zero =>
    change (intCoord x i-intCoord y i).natAbs = (intCoord y i-intCoord x i).natAbs
    rw [← Int.natAbs_neg (intCoord x i-intCoord y i), neg_sub]
  | succ k => simp only [coordDist, Nat.dist_comm]

theorem periodic_coord_step (k : ℕ) (hk : 3 ≤ k+1) (u : ZMod (k+1)) :
    min (Nat.dist u.val (u+1).val) ((k+1)-Nat.dist u.val (u+1).val) = 1 := by
  rw [ZMod.val_add, ZMod.val_one'' (by omega)]
  have hu := ZMod.val_lt u
  by_cases hw : u.val+1 = k+1
  · simp only [hw, Nat.mod_self, Nat.dist_zero_right]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : u.val+1 < k+1)]
    unfold Nat.dist
    omega

theorem cast_eq_of_small {K : ℕ} {u v : ℤ} (hsmall : |v-u| < (K : ℤ))
    (he : (u : ZMod K) = (v : ZMod K)) : u = v := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub u v K).mp he
  have hz : v-u = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_natCast]
    have h := Int.natCast_natAbs (v-u)
    omega)
  omega

theorem projected_step_delta (K : ℕ) (hK : 3 ≤ K) (x y : Vertex)
    (hxy : face x y) (i : Fin 3) :
    intCoord (stepDelta (project K x) (project K y)) i = intCoord y i-intCoord x i := by
  obtain ⟨j, hj, hrest⟩ := hxy
  have hb : |intCoord y i-intCoord x i| ≤ 1 := by
    by_cases hi : i = j
    · subst i
      change (intCoord x j-intCoord y j).natAbs = 1 at hj
      obtain hj | hj := Int.natAbs_eq_iff.mp hj
      · rw [show intCoord y j-intCoord x j = -1 by omega]
        norm_num
      · rw [show intCoord y j-intCoord x j = 1 by omega]
        norm_num
    · have h := hrest i hi
      change intCoord x i = intCoord y i at h
      simp [h]
  change (if K = 0 then _ else _ : Vertex).coord i = _
  simp only [ite_eq_right (by omega : K ≠ 0)]
  change (if (intCoord y i : ZMod K) = (intCoord x i : ZMod K)+1 then (1 : ℤ)
      else if (intCoord x i : ZMod K) = (intCoord y i : ZMod K)+1 then -1 else 0) = _
  split_ifs with hp hm
  · have h := cast_eq_of_small (K := K) (u := intCoord y i) (v := intCoord x i+1)
      (by obtain ⟨_, _⟩ := abs_le.mp hb; apply abs_lt.mpr; constructor <;> omega) (by simpa using hp)
    omega
  · have h := cast_eq_of_small (K := K) (u := intCoord x i) (v := intCoord y i+1)
      (by obtain ⟨_, _⟩ := abs_le.mp hb; apply abs_lt.mpr; constructor <;> omega) (by simpa using hm)
    omega
  · have hp' : intCoord y i-intCoord x i ≠ 1 := by
      intro he
      apply hp
      have he' : intCoord y i = intCoord x i+1 := by omega
      rw [he', Int.cast_add, Int.cast_one]
    have hm' : intCoord y i-intCoord x i ≠ -1 := by
      intro he
      apply hm
      have he' : intCoord x i = intCoord y i+1 := by omega
      rw [he', Int.cast_add, Int.cast_one]
    obtain ⟨_, _⟩ := abs_le.mp hb
    omega

theorem projected_face (K : ℕ) (hK : 3 ≤ K) (x y : Vertex) (hxy : face x y) :
    face (project K x) (project K y) := by
  obtain ⟨i, hi, hrest⟩ := hxy
  refine ⟨i, ?_, ?_⟩
  · change (intCoord x i-intCoord y i).natAbs = 1 at hi
    obtain hi | hi := Int.natAbs_eq_iff.mp hi
    · have he : (project K x).coord i = (project K y).coord i+1 := by
        change (intCoord x i : ZMod K) = (intCoord y i : ZMod K)+1
        rw [show intCoord x i = intCoord y i+1 by omega, Int.cast_add, Int.cast_one]
      rw [coordDist_symm]
      cases K with
      | zero => omega
      | succ k =>
        change min (Nat.dist _ _) ((k+1)-Nat.dist _ _) = 1
        rw [he]
        exact periodic_coord_step k hK _
    · have he : (project K y).coord i = (project K x).coord i+1 := by
        change (intCoord y i : ZMod K) = (intCoord x i : ZMod K)+1
        rw [show intCoord y i = intCoord x i+1 by omega, Int.cast_add, Int.cast_one]
      cases K with
      | zero => omega
      | succ k =>
        change min (Nat.dist _ _) ((k+1)-Nat.dist _ _) = 1
        rw [he]
        exact periodic_coord_step k hK _
  · intro j hj
    change (intCoord x j : ZMod K) = (intCoord y j : ZMod K)
    have h := hrest j hj
    change intCoord x j = intCoord y j at h
    rw [h]

theorem zip_dropLast_tail {A : Type*} (W : List A) :
    W.zip W.tail = W.dropLast.zip W.tail := by
  induction W using List.twoStepInduction with
  | nil => rfl
  | singleton x => rfl
  | cons_cons x y t _ ih => simpa using congrArg (List.cons (x,y)) (ih y)

theorem closed_of_chain_append {K : ℕ} (a : Cell K) (P : List (Cell K))
    (h : ((a :: P) ++ [a]).IsChain face) : closed (a :: P) := by
  intro i hi
  have hbound : i+1 < ((a :: P) ++ [a]).length := by
    simp only [List.length_cons] at hi
    simp only [List.length_append, List.length_cons]
    omega
  have hstep := List.isChain_iff_getElem.mp h i hbound
  have hii : i < (a :: P).length := hi
  by_cases hn : i+1 < (a :: P).length
  · rw [Nat.mod_eq_of_lt hn, atCell_eq_getElem _ i hi, atCell_eq_getElem _ (i+1) hn]
    simpa only [List.getElem_append_left hi, List.getElem_append_left hn] using hstep
  · have he : i+1 = (a :: P).length := by omega
    rw [he, Nat.mod_self, atCell_eq_getElem _ i hi]
    have hget : ((a :: P) ++ [a])[i+1]'hbound = a := by
      rw [List.getElem_append_right (by omega)]
      simp [he]
    rw [List.getElem_append_left hi, hget] at hstep
    exact hstep

theorem projected_open_sum (K : ℕ) (hK : 3 ≤ K) (W : List Vertex)
    (hw : W.IsChain face) (a b : Vertex) (hh : W.head? = some a)
    (hl : W.getLast? = some b) (i : Fin 3) :
    ((W.zip W.tail).map fun e => intCoord (stepDelta (project K e.1) (project K e.2)) i).sum =
      intCoord b i-intCoord a i := by
  induction W using List.twoStepInduction generalizing a b with
  | nil => simp at hh
  | singleton x =>
    have hxa : x = a := by simpa using hh
    have hxb : x = b := by simpa using hl
    subst a
    subst b
    simp
  | cons_cons x y t _ ih =>
    have hxa : x = a := by simpa using hh
    subst a
    have hyb : (y :: t).getLast? = some b := by simpa only [List.getLast?_cons_cons] using hl
    have hs := ih y hw.tail y b rfl hyb
    simp only [List.tail_cons] at hs
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [projected_step_delta K hK x y hw.rel i, hs]
    omega

theorem projected_edges_append (K : ℕ) (a b : Vertex) (P : List Vertex)
    (he : project K b = project K a) :
    edges ((((a :: P) ++ [b]).dropLast).map (project K)) =
      (List.zip ((a :: P) ++ [b]) (((a :: P) ++ [b]).tail)).map
        (fun e => (project K e.1, project K e.2)) := by
  rw [zip_dropLast_tail]
  simp only [List.dropLast_concat, List.tail_append_of_ne_nil (by simp : a :: P ≠ []),
    List.tail_cons, edges, List.map_cons, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero]
  rw [show [project K a] = [b].map (project K) by simp [he], ← List.map_append, ← List.map_cons, List.zip_map]
  rfl

theorem openProjectionHomology : OpenProjectionHomologyStatement := by
  intro K hK a W hw hh hl
  let b := ofInt fun i => intCoord a i + if i = 0 then (K : ℤ) else 0
  have hlast : W.getLast? = some b := hl
  obtain ⟨U, hU⟩ := List.getLast?_eq_some_iff.mp hlast
  have hne : U ≠ [] := by
    intro hu
    have he : b = a := by simpa [hU, hu] using hh
    have hc := congrArg (fun x => intCoord x 0) he
    change intCoord a 0 + (K : ℤ) = intCoord a 0 at hc
    omega
  obtain ⟨c, P, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hca : c = a := by simpa [hU] using hh
  subst c
  have hp : project K b = project K a := by
    apply cell_ext
    intro i
    change ((intCoord a i + if i = 0 then (K : ℤ) else 0 : ℤ) : ZMod K) = _
    split_ifs <;> simp [project]
  have hchain := List.isChain_map_of_isChain (project K) (projected_face K hK) ((openWalk_iff_chain _).1 hw)
  have hc : closed (W.dropLast.map (project K)) := by
    rw [hU, List.dropLast_concat]
    apply closed_of_chain_append
    simpa [hU, hp] using hchain
  refine ⟨hc, ?_⟩
  intro i
  unfold homology
  rw [ite_eq_right (by omega : K ≠ 0), hU, projected_edges_append K a b P hp,
    List.map_map]
  have hs := projected_open_sum K hK W ((openWalk_iff_chain _).1 hw) a b hh hlast i
  rw [hU] at hs
  dsimp only [Function.comp_def]
  rw [hs]
  change (intCoord a i + (if i = 0 then (K : ℤ) else 0) - intCoord a i) / (K : ℤ) = _
  split_ifs
  · simp only [add_sub_cancel_left]
    exact Int.ediv_self (by omega)
  · simp

end SFLean.Full.Routes.Fix.Reuse.RTW072
