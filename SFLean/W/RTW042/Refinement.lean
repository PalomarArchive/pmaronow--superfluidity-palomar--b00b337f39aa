module

public import SFLean.W.RTW042.StepBounds

@[expose] public section

noncomputable section
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW042

lemma cyclic_succ_dist {K : ℕ} (hK : 3 ≤ K) (x : ZMod K) :
    min (Nat.dist x.val (x+1).val) (K - Nat.dist x.val (x+1).val) = 1 := by
  let : NeZero K := ⟨by omega⟩
  have hx := ZMod.val_lt x
  have hone : (1 : ZMod K).val = 1 := by
    simpa using (ZMod.val_natCast_of_lt (n := K) (a := 1) (by omega))
  rw [ZMod.val_add, hone]
  by_cases h : x.val+1 < K
  · rw [Nat.mod_eq_of_lt h]
    unfold Nat.dist
    omega
  · have heq : x.val+1 = K := by omega
    rw [heq, Nat.mod_self]
    unfold Nat.dist
    omega

lemma face_of_coord_unit {K : ℕ} (hK : 3 ≤ K) (x y : Cell K) (i : Fin 3)
    (hi : y.coord i = x.coord i + 1 ∨ x.coord i = y.coord i + 1)
    (hj : ∀ j, j ≠ i → x.coord j = y.coord j) : face x y := by
  refine ⟨i, ?_, hj⟩
  cases K with
  | zero => omega
  | succ k =>
    change min (Nat.dist (x.coord i).val (y.coord i).val)
      (k+1 - Nat.dist (x.coord i).val (y.coord i).val) = 1
    rcases hi with hi | hi
    · rw [hi]
      exact cyclic_succ_dist hK (x.coord i)
    · rw [hi]
      simpa only [Nat.dist_comm] using cyclic_succ_dist hK (y.coord i)

lemma face_project_step {K : ℕ} (hK : 3 ≤ K) (x y : Vertex) (i : Fin 3)
    (hi : (intCoord y i - intCoord x i).natAbs = 1)
    (hj : ∀ j, j ≠ i → intCoord x j = intCoord y j) :
    face (project K x) (project K y) := by
  apply face_of_coord_unit hK _ _ i
  · have hi' : intCoord y i - intCoord x i = 1 ∨
        intCoord y i - intCoord x i = -1 := by omega
    rcases hi' with hi' | hi'
    · left
      change (intCoord y i : ZMod K) = (intCoord x i : ZMod K) + 1
      have heq : intCoord y i = intCoord x i + 1 := by omega
      rw [heq, Int.cast_add, Int.cast_one]
    · right
      change (intCoord x i : ZMod K) = (intCoord y i : ZMod K) + 1
      have heq : intCoord x i = intCoord y i + 1 := by omega
      rw [heq, Int.cast_add, Int.cast_one]
  · intro j hj'
    exact congrArg (fun z : ℤ => (z : ZMod K)) (hj j hj')

lemma axisTail_small (x : Vertex) (i : Fin 3) (d : ℤ) (hd : d.natAbs ≤ 1) :
    axisTail x i d = if d = 0 then [] else
      [ofInt fun j => intCoord x j + if j = i then d else 0] := by
  have hd' : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases hd' with rfl | rfl | rfl <;> simp [axisTail, List.range_succ]

lemma intCoord_ofInt (f : Fin 3 → ℤ) (i : Fin 3) : intCoord (ofInt f) i = f i := rfl

lemma axisTail_vector (a b c d : ℤ) (i : Fin 3) (hd : d.natAbs ≤ 1) :
    axisTail (ofInt ![a,b,c]) i d = if d = 0 then [] else
      [ofInt ![a + (if (0:Fin 3) = i then d else 0),
        b + (if (1:Fin 3) = i then d else 0),
        c + (if (2:Fin 3) = i then d else 0)]] := by
  rw [axisTail_small _ _ _ hd]
  by_cases h : d = 0
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    apply congrArg (fun f : Fin 3 → ℤ => [ofInt f])
    funext j
    fin_cases j <;> rfl

lemma face_vector_first {K : ℕ} (hK : 3 ≤ K) (a b c : ℤ) :
    face (project K (ofInt ![a,b,c])) (project K (ofInt ![a+1,b,c])) := by
  apply face_project_step hK _ _ 0
  · simp [intCoord_ofInt]
  · intro j hj
    fin_cases j <;> simp_all [intCoord_ofInt]

lemma face_vector_second {K : ℕ} (hK : 3 ≤ K) (a b c d : ℤ)
    (hd : d.natAbs = 1) :
    face (project K (ofInt ![a,b,c])) (project K (ofInt ![a,b+d,c])) := by
  apply face_project_step hK _ _ 1
  · simpa [intCoord_ofInt] using hd
  · intro j hj
    fin_cases j <;> simp_all [intCoord_ofInt]

lemma face_vector_third {K : ℕ} (hK : 3 ≤ K) (a b c d : ℤ)
    (hd : d.natAbs = 1) :
    face (project K (ofInt ![a,b,c])) (project K (ofInt ![a,b,c+d])) := by
  apply face_project_step hK _ _ 2
  · simpa [intCoord_ofInt] using hd
  · intro j hj
    fin_cases j <;> simp_all [intCoord_ofInt]

lemma refine_vector_data {K : ℕ} (hK : 3 ≤ K) (a b c d e : ℤ)
    (hd : d.natAbs ≤ 1) (he : e.natAbs ≤ 1) :
    let x := ofInt ![a,b,c]
    let y := ofInt ![a+1,b+d,c+e]
    (refine x y).IsChain (fun x y => face (project K x) (project K y)) ∧
    (refine x y).head? = some x ∧ (refine x y).getLast? = some y := by
  dsimp only
  have hd' : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  have he' : e = -1 ∨ e = 0 ∨ e = 1 := by omega
  rcases hd' with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
    simp [refine, intCoord_ofInt, axisTail_vector, List.isChain_cons_cons,
      face_vector_first hK, face_vector_second hK, face_vector_third hK]

lemma vertex_eq_of_coords (x y : Vertex) (h : ∀ i, intCoord x i = intCoord y i) :
    x = y := by
  cases x with
  | mk x =>
    cases y with
    | mk y =>
      congr
      funext i
      exact h i

lemma refine_small_data {K : ℕ} (hK : 3 ≤ K) (x y : Vertex)
    (h0 : intCoord y 0 - intCoord x 0 = 1)
    (h1 : (intCoord y 1 - intCoord x 1).natAbs ≤ 1)
    (h2 : (intCoord y 2 - intCoord x 2).natAbs ≤ 1) :
    (refine x y).IsChain (fun x y => face (project K x) (project K y)) ∧
    (refine x y).head? = some x ∧ (refine x y).getLast? = some y := by
  have hx : ofInt ![intCoord x 0,intCoord x 1,intCoord x 2] = x := by
    apply vertex_eq_of_coords
    intro i
    fin_cases i <;> rfl
  have hy : ofInt ![intCoord x 0+1,
      intCoord x 1+(intCoord y 1-intCoord x 1),
      intCoord x 2+(intCoord y 2-intCoord x 2)] = y := by
    apply vertex_eq_of_coords
    intro i
    fin_cases i
    · change intCoord x 0 + 1 = intCoord y 0
      omega
    · change intCoord x 1 + (intCoord y 1-intCoord x 1) = intCoord y 1
      omega
    · change intCoord x 2 + (intCoord y 2-intCoord x 2) = intCoord y 2
      omega
  simpa only [hx,hy] using refine_vector_data hK
    (intCoord x 0) (intCoord x 1) (intCoord x 2)
    (intCoord y 1-intCoord x 1) (intCoord y 2-intCoord x 2) h1 h2

lemma winding_refine_data (K : ℕ) (hK : 20 ≤ K) (ω : WindingSeed K)
    (s : ℕ) (hs : s < K) :
    (refine (windingBase K ω s) (windingBase K ω (s+1))).IsChain
      (fun x y => face (project K x) (project K y)) ∧
    (refine (windingBase K ω s) (windingBase K ω (s+1))).head? =
      some (windingBase K ω s) ∧
    (refine (windingBase K ω s) (windingBase K ω (s+1))).getLast? =
      some (windingBase K ω (s+1)) := by
  obtain ⟨h0,h1,h2⟩ := winding_base_step K ω s hs
  exact refine_small_data (by omega) _ _ h0 h1 h2

lemma chain_glue {A : Type*} {r : A → A → Prop} (P Q : List A) (a : A)
    (hP : (P ++ [a]).IsChain r) (hQ : Q.IsChain r) (ha : Q.head? = some a) :
    (P ++ Q).IsChain r := by
  obtain ⟨T,rfl⟩ := List.head?_eq_some_iff.mp ha
  exact List.isChain_split.mpr ⟨hP,hQ⟩

lemma segment_chain_data (r : Vertex → Vertex → Prop) (n : ℕ) (b : ℕ → Vertex)
    (h : ∀ s < n, (refine (b s) (b (s+1))).IsChain r ∧
      (refine (b s) (b (s+1))).head? = some (b s) ∧
      (refine (b s) (b (s+1))).getLast? = some (b (s+1))) :
    (SFLean.Full.Routes.segment n b).IsChain r ∧
    (SFLean.Full.Routes.segment n b).head? = some (b 0) ∧
    (SFLean.Full.Routes.segment n b).getLast? = some (b n) := by
  induction n with
  | zero => simp [SFLean.Full.Routes.segment]
  | succ n ih =>
    obtain ⟨hc,hh,_⟩ := ih (fun s hs => h s (by omega))
    obtain ⟨hsc,hsh,hsl⟩ := h n (by omega)
    have hend : (refine (b n) (b (n+1))).dropLast ++ [b (n+1)] =
        refine (b n) (b (n+1)) :=
      List.dropLast_append_getLast? _ (by rw [hsl]; rfl)
    have heq : SFLean.Full.Routes.segment (n+1) b =
        (List.range n).flatMap (fun s => (refine (b s) (b (s+1))).dropLast) ++
          refine (b n) (b (n+1)) := by
      simp only [SFLean.Full.Routes.segment, List.range_succ, List.flatMap_append,
        List.flatMap_singleton, List.append_assoc, hend]
    refine ⟨?_, ?_, ?_⟩
    · rw [heq]
      exact chain_glue _ _ _ hc hsc hsh
    · rw [heq]
      simpa only [SFLean.Full.Routes.segment, List.head?_append,
        List.head?_singleton, hsh] using hh
    · simp [SFLean.Full.Routes.segment]

lemma closed_of_chain {K : ℕ} (P : List (Cell K)) (a : Cell K)
    (hc : (P ++ [a]).IsChain face) (hh : P.head? = some a) : closed P := by
  have hat (i : ℕ) (hi : i < P.length) : atCell P i = P[i] := by
    simp [atCell, List.getElem?_eq_getElem hi]
  have hzero : atCell P 0 = a := by
    simpa only [List.head?_eq_getElem?, atCell, Option.getD_some] using
      congrArg (fun z : Option (Cell K) => z.getD default) hh
  intro i hi
  have hstep := hc.getElem i (by simp only [List.length_append, List.length_singleton]; omega)
  by_cases hs : i+1 < P.length
  · rw [Nat.mod_eq_of_lt hs, hat i hi, hat (i+1) hs]
    simpa only [List.getElem_append_left hi, List.getElem_append_left hs] using hstep
  · have heq : i+1 = P.length := by omega
    rw [heq, Nat.mod_self, hzero, hat i hi]
    simpa only [List.getElem_append_left hi, heq,
      List.getElem_append_right (le_refl P.length), Nat.sub_self,
      List.getElem_cons_zero] using hstep

end SFLean.Full.W.RTW042
