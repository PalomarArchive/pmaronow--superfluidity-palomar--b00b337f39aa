module

public import SFLean.Full.Routes.GeometryNodes
public import Mathlib.Tactic.Abel

@[expose] public section

namespace SFLean.Full.W.RTW032

open SFLean.Full.Routes

lemma cell_ext {K : ℕ} {x y : Cell K} (h : ∀ i, x.coord i = y.coord i) : x = y := by
  cases x
  cases y
  congr 1
  exact funext h

lemma coordinate_displacement {K : ℕ} [NeZero K] (u v : ZMod K) :
    ∃ d : ℤ, (d : ZMod K) = v - u ∧
      d.natAbs = min (Nat.dist u.val v.val) (K - Nat.dist u.val v.val) := by
  have hu := ZMod.val_lt u
  have hv := ZMod.val_lt v
  by_cases huv : u.val ≤ v.val
  · rw [Nat.dist_eq_sub_of_le huv]
    by_cases hd : v.val - u.val ≤ K - (v.val - u.val)
    · refine ⟨(v.val : ℤ) - u.val, by simp, ?_⟩
      rw [min_eq_left hd]
      omega
    · refine ⟨(v.val : ℤ) - u.val - K, by simp, ?_⟩
      rw [min_eq_right (by omega)]
      omega
  · rw [Nat.dist_eq_sub_of_le_right (by omega)]
    by_cases hd : u.val - v.val ≤ K - (u.val - v.val)
    · refine ⟨(v.val : ℤ) - u.val, by simp, ?_⟩
      rw [min_eq_left hd]
      omega
    · refine ⟨(v.val : ℤ) - u.val + K, by simp, ?_⟩
      rw [min_eq_right (by omega)]
      omega

lemma rangeAdj_lift {K r : ℕ} (hK : K ≠ 0) (x : Vertex) (v : Cell K)
    (h : rangeAdj r (project K x) v) :
    ∃ y : Vertex, project K y = v ∧ rangeAdj r x y := by
  classical
  cases K with
  | zero => exact (hK rfl).elim
  | succ k =>
    choose d hd hbd using fun i =>
      coordinate_displacement ((project (k+1) x).coord i) (v.coord i)
    let y := ofInt fun i => intCoord x i + d i
    have hp : project (k+1) y = v := by
      apply cell_ext
      intro i
      change ((intCoord x i + d i : ℤ) : ZMod (k+1)) = v.coord i
      rw [Int.cast_add, hd i]
      change (project (k+1) x).coord i +
        (v.coord i - (project (k+1) x).coord i) = v.coord i
      abel
    refine ⟨y, hp, ?_, ?_⟩
    · intro he
      exact h.1 (by rw [he, hp])
    · apply Finset.sup_le
      intro i _
      have hi := (Finset.le_sup (f := coordDist (project (k+1) x) v)
        (Finset.mem_univ i)).trans h.2
      change min (Nat.dist ((project (k+1) x).coord i).val (v.coord i).val)
        (k+1 - Nat.dist ((project (k+1) x).coord i).val (v.coord i).val) ≤ r at hi
      change (intCoord x i - (intCoord x i + d i)).natAbs ≤ r
      rw [show intCoord x i - (intCoord x i + d i) = -d i by omega,
        Int.natAbs_neg, hbd i]
      exact hi

lemma periodShift_project (K : ℕ) (t x : Vertex) :
    project K (periodShift K t x) = project K x := by
  apply cell_ext
  intro i
  change ((intCoord x i + (K : ℤ) * intCoord t i : ℤ) : ZMod K) =
    (intCoord x i : ZMod K)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, add_zero]

lemma periodShift_cancel (K : ℕ) (t x : Vertex) :
    periodShift K (ofInt fun i => -intCoord t i) (periodShift K t x) = x := by
  apply cell_ext
  intro i
  change intCoord x i + (K : ℤ) * intCoord t i + (K : ℤ) * -intCoord t i =
    intCoord x i
  simp only [mul_neg, add_neg_cancel_right]

lemma periodShift_injective (K : ℕ) (t : Vertex) :
    Function.Injective (periodShift K t) := by
  intro x y h
  apply cell_ext
  intro i
  have hi := congrArg (fun z => intCoord z i) h
  change intCoord x i + (K : ℤ) * intCoord t i =
    intCoord y i + (K : ℤ) * intCoord t i at hi
  change intCoord x i = intCoord y i
  exact add_right_cancel hi

lemma periodShift_dist (K : ℕ) (t x y : Vertex) :
    dist (periodShift K t x) (periodShift K t y) = dist x y := by
  unfold Routes.dist
  congr 1
  funext i
  change (intCoord x i + (K : ℤ) * intCoord t i -
    (intCoord y i + (K : ℤ) * intCoord t i)).natAbs =
    (intCoord x i - intCoord y i).natAbs
  rw [add_sub_add_right_eq_sub]

lemma component_project_surj {K r : ℕ} (hK : K ≠ 0) (C : Set (Cell K))
    (hc : connected r C) (a : Vertex) (ha : project K a ∈ C) :
    ∀ v ∈ C, ∃ x ∈ component r (project K ⁻¹' C) a, project K x = v := by
  intro v hv
  have hp := (hc.2 (project K a) ha v hv).2.2
  induction hp with
  | refl => exact ⟨a, ⟨ha, ha, .refl⟩, rfl⟩
  | @tail u v hp huv ih =>
    obtain ⟨x, hx, hpx⟩ := ih huv.1
    obtain ⟨y, hpy, hxy⟩ := rangeAdj_lift hK x v (by rw [hpx]; exact huv.2.2)
    have hy : y ∈ project K ⁻¹' C := by
      change project K y ∈ C
      rw [hpy]
      exact huv.2.1
    exact ⟨y, ⟨ha, hy, hx.2.2.tail ⟨hx.2.1, hy, hxy⟩⟩, hpy⟩

lemma vertex_dist_symm (x y : Vertex) : dist x y = dist y x := by
  unfold Routes.dist
  congr 1
  funext i
  change (intCoord x i - intCoord y i).natAbs = (intCoord y i - intCoord x i).natAbs
  omega

lemma vertex_reaches_symm {r : ℕ} {B : Set Vertex} {x y : Vertex}
    (h : reaches r B x y) : reaches r B y x := by
  rcases h with ⟨hx, hy, hp⟩
  refine ⟨hy, hx, ?_⟩
  clear hx hy
  induction hp with
  | refl => exact .refl
  | @tail u v hp huv ih =>
    apply ih.head
    refine ⟨huv.2.1, huv.1, huv.2.2.1.symm, ?_⟩
    rw [vertex_dist_symm]
    exact huv.2.2.2

lemma component_eq_of_mem {r : ℕ} {B : Set Vertex} {x y : Vertex}
    (hy : y ∈ component r B x) : component r B y = component r B x := by
  apply Set.ext
  intro z
  constructor
  · intro hz
    exact ⟨hy.1, hz.2.1, hy.2.2.trans hz.2.2⟩
  · intro hz
    exact ⟨hy.2.1, hz.2.1, (vertex_reaches_symm hy).2.2.trans hz.2.2⟩

lemma periodShift_reaches {K r : ℕ} {C : Set (Cell K)} {x y : Vertex} (t : Vertex)
    (h : reaches r (project K ⁻¹' C) x y) :
    reaches r (project K ⁻¹' C) (periodShift K t x) (periodShift K t y) := by
  have hm : ∀ z ∈ project K ⁻¹' C, periodShift K t z ∈ project K ⁻¹' C := by
    intro z hz
    simpa only [Set.mem_preimage, periodShift_project] using hz
  refine ⟨hm x h.1, hm y h.2.1, ?_⟩
  apply h.2.2.lift (periodShift K t)
  intro u v huv
  refine ⟨hm u huv.1, hm v huv.2.1, ?_, ?_⟩
  · exact fun he => huv.2.2.1 (periodShift_injective K t he)
  · simpa only [periodShift_dist] using huv.2.2.2

lemma periodShift_component (K r : ℕ) (C : Set (Cell K)) (t a : Vertex) :
    periodShift K t '' component r (project K ⁻¹' C) a =
      component r (project K ⁻¹' C) (periodShift K t a) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact periodShift_reaches t hx
  · intro hy
    let t' := ofInt fun i => -intCoord t i
    refine ⟨periodShift K t' y, ?_, ?_⟩
    · have h := periodShift_reaches t' hy
      rw [periodShift_cancel] at h
      exact h
    · apply cell_ext
      intro i
      change intCoord y i + (K : ℤ) * -intCoord t i + (K : ℤ) * intCoord t i =
        intCoord y i
      simp only [mul_neg]
      abel

lemma eq_periodShift_of_project_eq {K : ℕ} {x y : Vertex}
    (h : project K x = project K y) : ∃ t : Vertex, periodShift K t x = y := by
  have hd : ∀ i, (K : ℤ) ∣ intCoord y i - intCoord x i := by
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (congrArg (fun z => z.coord i) h).symm
  choose d hd using hd
  refine ⟨ofInt d, ?_⟩
  apply cell_ext
  intro i
  change intCoord x i + (K : ℤ) * d i = intCoord y i
  rw [← hd i]
  omega

theorem LiftClassificationStatement_holds : SFLean.Full.Routes.LiftClassificationStatement := by
  intro K r C _hr hperiod _hsmall hc a ha D hD
  obtain ⟨b, hb, rfl⟩ := hD
  obtain ⟨c, hc', hpc⟩ :=
    component_project_surj (by omega) (C : Set (Cell K)) hc b hb (project K a) ha
  obtain ⟨t, ht⟩ := eq_periodShift_of_project_eq hpc.symm
  refine ⟨t, ?_⟩
  rw [periodShift_component, ht]
  exact (component_eq_of_mem hc').symm

end SFLean.Full.W.RTW032
