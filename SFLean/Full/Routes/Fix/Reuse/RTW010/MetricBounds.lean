module

-- Reused proof work from RTW010.
public import SFLean.Full.Routes.EnvironmentNodes
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! Coordinate bounds and finite-component geometry for the activity estimate. -/

noncomputable section
open scoped BigOperators Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW010

open SFLean.Full.Routes

theorem coordDist_eq_minAbs {K : ℕ} (x y : Cell K) (i : Fin 3) :
    coordDist x y i = (x.coord i-y.coord i).valMinAbs.natAbs := by
  cases K with
  | zero => rfl
  | succ k =>
    by_cases h : (y.coord i).val ≤ (x.coord i).val
    · simp only [coordDist, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h,
        Nat.dist_eq_sub_of_le_right h]
    · have h' : (x.coord i).val ≤ (y.coord i).val := by omega
      rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]
      simp only [coordDist, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h',
        Nat.dist_eq_sub_of_le h']

theorem distance_symm {K : ℕ} (x y : Cell K) : Routes.dist x y = Routes.dist y x := by
  unfold Routes.dist
  apply Finset.sup_congr rfl
  intro i hi
  rw [coordDist_eq_minAbs, coordDist_eq_minAbs, ← ZMod.natAbs_valMinAbs_neg, neg_sub]

theorem coordDist_triangle {K : ℕ} (x y z : Cell K) (i : Fin 3) :
    coordDist x z i ≤ coordDist x y i + coordDist y z i := by
  simp only [coordDist_eq_minAbs]
  calc
    _ = ((x.coord i-y.coord i)+(y.coord i-z.coord i)).valMinAbs.natAbs := by
      congr 2
      abel
    _ ≤ ((x.coord i-y.coord i).valMinAbs+(y.coord i-z.coord i).valMinAbs).natAbs :=
      ZMod.natAbs_valMinAbs_add_le _ _
    _ ≤ _ := Int.natAbs_add_le _ _

theorem coordDist_le_distance {K : ℕ} (x y : Cell K) (i : Fin 3) :
    coordDist x y i ≤ Routes.dist x y := Finset.le_sup (Finset.mem_univ i)

theorem distance_triangle {K : ℕ} (x y z : Cell K) :
    Routes.dist x z ≤ Routes.dist x y + Routes.dist y z := by
  apply Finset.sup_le
  intro i hi
  exact (coordDist_triangle x y z i).trans
    (Nat.add_le_add (coordDist_le_distance x y i) (coordDist_le_distance y z i))

theorem distance_self {K : ℕ} (x : Cell K) : Routes.dist x x = 0 := by
  simp [Routes.dist, coordDist_eq_minAbs]

def offsets (r : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(r:ℤ)) r

theorem offsets_card (r : ℕ) : (offsets r).card = (2*r+1)^3 := by
  have hc : (Finset.Icc (-(r:ℤ)) r).card = 2*r+1 := by rw [Int.card_Icc]; omega
  simp [offsets, Fintype.card_piFinset, hc]

theorem ballCount : BallCountStatement := by
  intro K hK r x F hF
  let box := (offsets r).image (fun d => (⟨fun i => x.coord i+(d i : ZMod K)⟩ : Cell K))
  have hsub : F ⊆ box := by
    intro y hy
    let d := fun i => (y.coord i-x.coord i).valMinAbs
    have hd : ∀ i, (d i).natAbs ≤ r := by
      intro i
      rw [← coordDist_eq_minAbs]
      exact (coordDist_le_distance y x i).trans (by rw [distance_symm]; exact hF y hy)
    refine Finset.mem_image.mpr ⟨d, ?_, ?_⟩
    · simp only [offsets, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hi : ((d i).natAbs : ℤ) ≤ r := by exact_mod_cast hd i
      rw [← Int.abs_eq_natAbs] at hi
      exact abs_le.mp hi
    · apply congrArg Cell.mk
      funext i
      simp [d]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (offsets_card r).le)

def finiteRangeGraph {K : ℕ} (r : ℕ) (F : Finset (Cell K)) : SimpleGraph (Cell K) where
  Adj x y := x ∈ F ∧ y ∈ F ∧ rangeAdj r x y
  symm := ⟨by
    intro x y h
    exact ⟨h.2.1, h.1, h.2.2.1.symm, by rw [distance_symm]; exact h.2.2.2⟩⟩
  loopless := ⟨by intro x h; exact h.2.2.1 rfl⟩

theorem walk_support_subset {K r : ℕ} {F : Finset (Cell K)} {x y : Cell K}
    (w : (finiteRangeGraph r F).Walk x y) (hx : x ∈ F) : w.support.toFinset ⊆ F := by
  induction w with
  | nil => simpa using hx
  | @cons a b z hab w ih =>
    intro t ht
    simp only [SimpleGraph.Walk.support_cons, List.mem_toFinset, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact hab.1
    · exact ih hab.2.1 (List.mem_toFinset.mpr ht)

theorem walk_distance_le {K r : ℕ} {F : Finset (Cell K)} {x y : Cell K}
    (w : (finiteRangeGraph r F).Walk x y) : Routes.dist x y ≤ r*w.length := by
  induction w with
  | nil => simp [distance_self]
  | @cons a b z hab w ih =>
    calc
      Routes.dist a z ≤ Routes.dist a b + Routes.dist b z := distance_triangle a b z
      _ ≤ r+r*w.length := Nat.add_le_add hab.2.2.2 ih
      _ = _ := by simp [Nat.mul_add, Nat.add_comm]

theorem finiteRange_reachable {K r : ℕ} {F : Finset (Cell K)} (hc : connected r (F : Set (Cell K)))
    {x y : Cell K} (hx : x ∈ F) (hy : y ∈ F) : (finiteRangeGraph r F).Reachable x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  exact (hc.2 x hx y hy).2.2

theorem componentSpan : ComponentSpanStatement := by
  intro K r F hK hc x hx y hy
  obtain ⟨w⟩ := finiteRange_reachable hc hx hy
  let q := w.toPath
  have hs := walk_support_subset q.val hx
  have hlen : q.val.length+1 ≤ F.card := by
    have hcard := Finset.card_le_card hs
    rw [List.toFinset_card_of_nodup q.nodup_support, SimpleGraph.Walk.length_support] at hcard
    exact hcard
  exact (walk_distance_le q.val).trans (Nat.mul_le_mul_left r (by omega))

theorem pointDistance_le_of_mem {K : ℕ} (x : Cell K) (Q : List (Cell K))
    {y : Cell K} (hy : y ∈ Q) : pointDistance x Q ≤ Routes.dist x y := by
  have hfold : ∀ (L : List ℕ) (a b : ℕ), b ∈ L → L.foldl min a ≤ b := by
    intro L
    induction L with
    | nil => simp
    | cons c L ih =>
      intro a b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · have hmono : ∀ L : List ℕ, ∀ a, L.foldl min a ≤ a := by
          intro L
          induction L with
          | nil => simp
          | cons d L ih => intro a; exact (ih _).trans (min_le_left _ _)
        exact (hmono L _).trans (min_le_right _ _)
      · exact ih _ _ hb
  exact hfold _ _ _ (List.mem_map.mpr ⟨y, hy, rfl⟩)

theorem animalAssignment : AnimalAssignmentStatement := by
  intro K r P Q F hK hr hQ hF
  obtain ⟨x, hx, z, hz, hxz⟩ := hF.2.1
  obtain ⟨y, hy, w, hw, hyw⟩ := hF.2.2
  have hzx : Routes.dist z x ≤ r := by rw [distance_symm]; exact hxz
  refine ⟨z, hz, x, hx, hzx, ?_⟩
  have hxy := componentSpan K r F hK hF.1 x hx y hy
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨x, hx⟩
  calc
    pointDistance z Q ≤ Routes.dist z w := pointDistance_le_of_mem z Q hw
    _ ≤ Routes.dist z x + Routes.dist x w := distance_triangle z x w
    _ ≤ r+(Routes.dist x y+Routes.dist y w) := Nat.add_le_add hzx (distance_triangle x y w)
    _ ≤ r+(r*(F.card-1)+r) := Nat.add_le_add_left (Nat.add_le_add hxy hyw) _
    _ = r*((F.card-1)+2) := by ring
    _ = r*(F.card+1) := by congr 1; omega

end SFLean.Full.Routes.Fix.Reuse.RTW010
