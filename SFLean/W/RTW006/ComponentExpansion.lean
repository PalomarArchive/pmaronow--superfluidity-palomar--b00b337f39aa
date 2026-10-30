module

public import SFLean.Full.Routes.EnvironmentNodes
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section
open scoped ENNReal BigOperators Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW006

theorem distance_symm {K : ℕ} (x y : Cell K) : Routes.dist x y = Routes.dist y x := by
  unfold Routes.dist
  congr 1
  funext i
  cases K with
  | zero =>
    exact (Int.natAbs_neg ((x.coord i : ℤ) - (y.coord i : ℤ))).symm.trans
      (congrArg Int.natAbs (neg_sub (x.coord i : ℤ) (y.coord i : ℤ)))
  | succ k => simp only [coordDist, Nat.dist_comm]

theorem rangeAdj_symm {K r : ℕ} {x y : Cell K} (h : rangeAdj r x y) :
    rangeAdj r y x := by
  exact ⟨h.1.symm, (distance_symm y x).trans_le h.2⟩

theorem reaches_refl {K r : ℕ} {B : Set (Cell K)} {x : Cell K} (hx : x ∈ B) :
    reaches r B x x := ⟨hx, hx, .refl⟩

theorem reaches_trans {K r : ℕ} {B : Set (Cell K)} {x y z : Cell K}
    (hxy : reaches r B x y) (hyz : reaches r B y z) : reaches r B x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem reaches_symm {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (h : reaches r B x y) : reaches r B y x := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨hy, hx, ?_⟩
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact (ih hab.1).head ⟨hab.2.1, hab.1, rangeAdj_symm hab.2.2⟩

theorem component_eq_of_reaches {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (hxy : reaches r B x y) : component r B y = component r B x := by
  ext z
  exact ⟨fun hyz => reaches_trans hxy hyz,
    fun hxz => reaches_trans (reaches_symm hxy) hxz⟩

theorem reaches_in_component {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (h : reaches r B x y) : reaches r (component r B x) x y := by
  obtain ⟨hx, hy, h⟩ := h
  induction h with
  | refl => exact reaches_refl (reaches_refl hx)
  | tail hxy hyz ih =>
    have hz : reaches r B x _ := ⟨hx, hyz.2.1, hxy.tail hyz⟩
    have ih := ih hyz.1
    exact ⟨ih.1, hz, ih.2.2.tail ⟨ih.2.1, hz, hyz.2.2⟩⟩

theorem component_connected {K r : ℕ} {B : Set (Cell K)} {x : Cell K} (hx : x ∈ B) :
    connected r (component r B x) := by
  refine ⟨⟨x, reaches_refl hx⟩, ?_⟩
  intro y hy z hz
  exact reaches_trans (reaches_symm (reaches_in_component hy)) (reaches_in_component hz)

theorem component_partition : ComponentPartitionStatement := by
  intro K r B _
  refine ⟨fun _ hx => reaches_refl hx, ?_, ?_, fun _ hx => component_connected hx⟩
  · intro x _ y hy
    exact hy.2.1
  · intro x _ y hy
    exact component_eq_of_reaches hy

def finiteComponent {K : ℕ} (r : ℕ) (V : Finset (Cell K)) (x : Cell K) :
    Finset (Cell K) := V.filter fun y => reaches r (V : Set (Cell K)) x y

theorem mem_finiteComponent {K r : ℕ} {V : Finset (Cell K)} {x y : Cell K} :
    y ∈ finiteComponent r V x ↔ reaches r (V : Set (Cell K)) x y := by
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨h.2.1, h⟩⟩

theorem coe_finiteComponent {K : ℕ} (r : ℕ) (V : Finset (Cell K)) (x : Cell K) :
    (finiteComponent r V x : Set (Cell K)) = component r (V : Set (Cell K)) x := by
  ext y
  exact mem_finiteComponent

theorem finiteComponent_eq_of_reaches {K r : ℕ} {V : Finset (Cell K)} {x y : Cell K}
    (hxy : reaches r (V : Set (Cell K)) x y) :
    finiteComponent r V y = finiteComponent r V x := by
  apply Finset.coe_injective
  simpa only [coe_finiteComponent] using component_eq_of_reaches hxy

theorem shared_of_reaches {K r : ℕ} {V : Finset (Cell K)} {P Q : List (Cell K)}
    {x y : Cell K} (hx : x ∈ shared r V P Q) (hxy : reaches r (V : Set (Cell K)) x y) :
    y ∈ shared r V P Q := by
  refine Finset.mem_filter.mpr ⟨hxy.2.1, ?_⟩
  change (∃ z ∈ component r (V : Set (Cell K)) y, z ∈ near r (cells P)) ∧
    (∃ z ∈ component r (V : Set (Cell K)) y, z ∈ near r (cells Q))
  rw [component_eq_of_reaches hxy]
  exact (Finset.mem_filter.mp hx).2

def sharedComponents {K : ℕ} (r : ℕ) (V : Finset (Cell K)) (P Q : List (Cell K)) :
    Finset (Finset (Cell K)) := (shared r V P Q).image (finiteComponent r V)

theorem sharedComponents_admissible {K r : ℕ} {V : Finset (Cell K)}
    {P Q : List (Cell K)} {F : Finset (Cell K)} (hF : F ∈ sharedComponents r V P Q) :
    admissible r P Q F := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hF
  obtain ⟨hxV, hP, hQ⟩ := Finset.mem_filter.mp hx
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_finiteComponent]
    exact component_connected hxV
  · obtain ⟨y, hy, hyP⟩ := hP
    exact ⟨y, mem_finiteComponent.mpr hy, hyP⟩
  · obtain ⟨y, hy, hyQ⟩ := hQ
    exact ⟨y, mem_finiteComponent.mpr hy, hyQ⟩

theorem sharedComponents_disjoint {K : ℕ} (r : ℕ) (V : Finset (Cell K))
    (P Q : List (Cell K)) :
    (sharedComponents r V P Q : Set (Finset (Cell K))).Pairwise
      (fun F G => Disjoint F G) := by
  intro F hF G hG hne
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hF
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hG
  apply Finset.disjoint_left.mpr
  intro z hzx hzy
  apply hne
  exact (finiteComponent_eq_of_reaches (mem_finiteComponent.mp hzx)).symm.trans
    (finiteComponent_eq_of_reaches (mem_finiteComponent.mp hzy))

theorem sharedComponents_biUnion {K : ℕ} (r : ℕ) (V : Finset (Cell K))
    (P Q : List (Cell K)) :
    (sharedComponents r V P Q).biUnion id = shared r V P Q := by
  ext x
  constructor
  · intro hx
    obtain ⟨F, hF, hxF⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hF
    exact shared_of_reaches hy (mem_finiteComponent.mp hxF)
  · intro hx
    exact Finset.mem_biUnion.mpr ⟨finiteComponent r V x,
      Finset.mem_image.mpr ⟨x, hx, rfl⟩,
      mem_finiteComponent.mpr (reaches_refl (Finset.mem_filter.mp hx).1)⟩

theorem sharedComponents_subset {K : ℕ} (r : ℕ) (V : Finset (Cell K))
    (P Q : List (Cell K)) : (sharedComponents r V P Q).biUnion id ⊆ V := by
  rw [sharedComponents_biUnion]
  exact Finset.filter_subset _ _

theorem sharedComponents_card {K : ℕ} (r : ℕ) (V : Finset (Cell K))
    (P Q : List (Cell K)) :
    ∑ F ∈ sharedComponents r V P Q, F.card = overlap r V P Q := by
  exact (Finset.card_biUnion (t := id) (sharedComponents_disjoint r V P Q)).symm.trans
    (congrArg Finset.card (sharedComponents_biUnion r V P Q))

theorem sharedComponents_product {K : ℕ} (r : ℕ) (V : Finset (Cell K))
    (P Q : List (Cell K)) (c : ℝ) :
    ENNReal.ofReal (Real.exp (c * overlap r V P Q)) =
      ∏ F ∈ sharedComponents r V P Q, ENNReal.ofReal (Real.exp (c * F.card)) := by
  rw [← sharedComponents_card r V P Q, Nat.cast_sum, Finset.mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

theorem ComponentExpansionStatement_holds : SFLean.Full.Routes.ComponentExpansionStatement := by
  intro K Rc P Q V c _ _ _
  let fs := sharedComponents Rc V P Q
  let w : Finset (Finset (Cell K)) → ℝ≥0∞ := fun gs =>
    if (∀ F ∈ gs, admissible Rc P Q F) ∧
        (gs : Set (Finset (Cell K))).Pairwise (fun F G => Disjoint F G) ∧
        (gs.biUnion id) ⊆ V then
      ∏ F ∈ gs, ENNReal.ofReal (Real.exp (c * F.card)) else 0
  have hvalid : (∀ F ∈ fs, admissible Rc P Q F) ∧
      (fs : Set (Finset (Cell K))).Pairwise (fun F G => Disjoint F G) ∧
      (fs.biUnion id) ⊆ V :=
    ⟨fun _ hF => sharedComponents_admissible hF,
      sharedComponents_disjoint Rc V P Q, sharedComponents_subset Rc V P Q⟩
  change ENNReal.ofReal (Real.exp (c * overlap Rc V P Q)) ≤ ∑' gs, w gs
  calc
    _ = w fs := by
      dsimp only [w]
      rw [ite_eq_left hvalid]
      exact sharedComponents_product Rc V P Q c
    _ ≤ _ := ENNReal.le_tsum fs

end SFLean.Full.W.RTW006
