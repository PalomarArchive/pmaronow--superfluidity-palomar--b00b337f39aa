module

-- Reused proof work from RTW071.
public import SFLean.Full.Routes.Fix.Reuse.RTW071.Components
public import OAI.Analysis.HardSphere.Geometry.DiscreteTorus
public import OAI.Analysis.HardSphere.Geometry.RoundBox

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.Routes.Fix.Reuse.RTW071

def toLattice (x : Vertex) : OAI.HardSphere.Lattice.Vertex := intCoord x

theorem toLattice_injective : Function.Injective toLattice := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact congrArg Cell.mk (show x = y from h)

theorem toLattice_ofInt (x : Fin 3 → ℤ) : toLattice (ofInt x) = x := rfl

theorem ofInt_toLattice (x : Vertex) : ofInt (toLattice x) = x := rfl

theorem integer_dist_le (r : ℕ) (x y : Vertex) :
    Routes.dist x y ≤ r ↔ ∀ i, |intCoord x i - intCoord y i| ≤ (r : ℤ) := by
  simp only [Routes.dist, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  change (∀ i, (intCoord x i - intCoord y i).natAbs ≤ r) ↔ _
  exact forall_congr' fun i => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Iff.rfl : (intCoord x i - intCoord y i).natAbs ≤ r ↔
      (intCoord x i - intCoord y i).natAbs ≤ r)

theorem integer_rangeAdj (r : ℕ) (x y : Vertex) : rangeAdj r x y ↔
    OAI.HardSphere.Lattice.rangeStep r (toLattice x) (toLattice y) := by
  rw [rangeAdj, OAI.HardSphere.Lattice.rangeStep, integer_dist_le]
  exact and_congr toLattice_injective.ne_iff.symm Iff.rfl

theorem coordDist_eq_minAbs {K : ℕ} [NeZero K] (x y : Cell K) (i : Fin 3) :
    coordDist x y i = ((x.coord i - y.coord i).valMinAbs).natAbs := by
  have hdist : coordDist x y i =
      min (Nat.dist (x.coord i).val (y.coord i).val)
        (K - Nat.dist (x.coord i).val (y.coord i).val) := by
    cases K with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ k => rfl
  rw [hdist]
  by_cases h : (y.coord i).val ≤ (x.coord i).val
  · rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h, Nat.dist_eq_sub_of_le_right h]
  · have h' : (x.coord i).val ≤ (y.coord i).val := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [← ZMod.natAbs_valMinAbs_neg (x.coord i - y.coord i), neg_sub,
      ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h', Nat.dist_eq_sub_of_le h']

theorem torus_rangeAdj {K : ℕ} [NeZero K] (r : ℕ) (x y : Cell K) : rangeAdj r x y ↔
    OAI.HardSphere.Lattice.torusRangeStep K r x.coord y.coord := by
  constructor
  · rintro ⟨hne, hd⟩
    refine ⟨fun he => hne (congrArg Cell.mk he),
      fun i => -((x.coord i - y.coord i).valMinAbs), ?_, ?_⟩
    · intro i
      rw [abs_neg, Int.abs_eq_natAbs]
      have hi : ((x.coord i - y.coord i).valMinAbs).natAbs ≤ r := by
        rw [← coordDist_eq_minAbs]
        exact (Finset.le_sup (s := Finset.univ) (f := coordDist x y) (Finset.mem_univ i)).trans hd
      exact_mod_cast hi
    · intro i
      simp only [Int.cast_neg, ZMod.coe_valMinAbs]
      ring
  · rintro ⟨hne, d, hd, he⟩
    refine ⟨fun h => hne (congrArg Cell.coord h), ?_⟩
    apply Finset.sup_le
    intro i _
    rw [coordDist_eq_minAbs]
    have hi : (((x.coord i - y.coord i).valMinAbs : ℤ) : ZMod K) = (-d i : ℤ) := by
      rw [ZMod.coe_valMinAbs, he i, Int.cast_neg]
      ring
    have hmin := ZMod.natAbs_min_of_le_div_two K
      (x.coord i - y.coord i).valMinAbs (-d i) hi (ZMod.natAbs_valMinAbs_le _)
    apply hmin.trans
    rw [Int.natAbs_neg]
    have := hd i
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this

theorem project_rangeAdj {K : ℕ} (hK : 2 < K) {x y : Vertex}
    (hxy : rangeAdj 1 x y) : rangeAdj 1 (project K x) (project K y) := by
  letI : NeZero K := ⟨by omega⟩
  apply (torus_rangeAdj 1 _ _).mpr
  exact OAI.HardSphere.Lattice.rangeStep_projection (by omega)
    ((integer_rangeAdj 1 x y).mp hxy)

theorem project_reaches {K : ℕ} (hK : 2 < K) {B : Set (Cell K)} {x y : Vertex}
    (hxy : reaches 1 (project K ⁻¹' B) x y) :
    reaches 1 B (project K x) (project K y) := by
  refine ⟨hxy.1, hxy.2.1, ?_⟩
  exact hxy.2.2.lift (project K) fun _ _ h =>
    ⟨h.1, h.2.1, project_rangeAdj hK h.2.2⟩

theorem lift_field_component_eq {K : ℕ} (hK : 2 < K) {B : Set (Cell K)}
    {x : Vertex} (hx : project K x ∈ B) :
    component 1 (project K ⁻¹' component 1 B (project K x)) x =
      component 1 (project K ⁻¹' B) x := by
  apply component_restrict (B := project K ⁻¹' B) (x := x) hx
  · exact fun _ h => component_subset B _ h
  · exact fun _ h => project_reaches hK h

theorem finite_lift_component {K : ℕ} (hK : 2 < K) {C : Set (Cell K)}
    (hC : C.Finite) (hsmall : C.ncard < K) (x : Vertex) :
    (component 1 (project K ⁻¹' C) x).Finite := by
  letI : NeZero K := ⟨by omega⟩
  let S := hC.toFinset.image Cell.coord
  rw [Set.ncard_eq_toFinset_card C hC] at hsmall
  have hsize : 1 * S.card < K := by
    simpa only [one_mul] using
      (Finset.card_image_le (s := hC.toFinset) (f := Cell.coord)).trans_lt hsmall
  obtain ⟨f, hf, hedge⟩ := OAI.HardSphere.Lattice.small_set_lift S 1 hsize
  let g : (Fin 3 → ZMod K) → (Fin 3 → ℤ) := fun u =>
    f u + (toLattice x - f (project K x).coord)
  apply (Set.finite_image_iff toLattice_injective.injOn).mp
  apply (S.finite_toSet.image g).subset
  rintro _ ⟨y, hy, rfl⟩
  have hS : ∀ z : Vertex, project K z ∈ C → (project K z).coord ∈ S := by
    intro z hz
    exact Finset.mem_image.mpr ⟨project K z, hC.mem_toFinset.mpr hz, rfl⟩
  have hperiod : toLattice y ∈ OAI.HardSphere.Lattice.periodicLift K 1 S (toLattice x) := by
    refine ⟨hS y hy.2.1, ?_⟩
    exact hy.2.2.lift toLattice fun u v huv =>
      ⟨hS u huv.1, hS v huv.2.1, (integer_rangeAdj 1 u v).mp huv.2.2⟩
  refine ⟨(project K y).coord, hS y hy.2.1, ?_⟩
  have hoff := OAI.HardSphere.Lattice.lift_offset_reach (by omega : 2*1<K) S f hf hedge hperiod
  change toLattice y - f (project K y).coord = toLattice x - f (project K x).coord at hoff
  change f (project K y).coord + (toLattice x - f (project K x).coord) = toLattice y
  rw [← hoff]
  abel

theorem integer_dist_zero (x y : Vertex) : Routes.dist x y = 0 ↔ x = y := by
  constructor
  · intro h
    apply toLattice_injective
    funext i
    have hi := (integer_dist_le 0 x y).mp h.le i
    dsimp [toLattice]
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hi (abs_nonneg _)))
  · rintro rfl
    exact dist_self x

theorem integer_dist_one (x y : Vertex) : Routes.dist x y = 1 ↔ rangeAdj 1 x y := by
  constructor
  · intro h
    exact ⟨fun he => by rw [he, dist_self] at h; omega, h.le⟩
  · rintro ⟨hne, hle⟩
    have hzero : Routes.dist x y ≠ 0 := fun h => hne ((integer_dist_zero x y).mp h)
    omega

theorem integer_face (x y : Vertex) : face x y ↔
    OAI.HardSphere.Lattice.nearestStep (toLattice x) (toLattice y) := by
  constructor
  · rintro ⟨i, hi, he⟩
    refine ⟨i, ?_, he⟩
    change (intCoord x i - intCoord y i).natAbs = 1 at hi
    change |intCoord x i - intCoord y i| = 1
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hi
  · rintro ⟨i, hi, he⟩
    refine ⟨i, ?_, he⟩
    change (intCoord x i - intCoord y i).natAbs = 1
    change |intCoord x i - intCoord y i| = 1 at hi
    rw [Int.abs_eq_natAbs] at hi
    exact_mod_cast hi

theorem face_rangeAdj {x y : Vertex} (hxy : face x y) : rangeAdj 1 x y := by
  exact (integer_rangeAdj 1 x y).mpr
    (OAI.HardSphere.Lattice.nearestStep_star ((integer_face x y).mp hxy))

end SFLean.Full.Routes.Fix.Reuse.RTW071
