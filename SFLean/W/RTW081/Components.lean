module

public import SFLean.Full.Routes.RouterNodes
public import Mathlib.Data.List.Chain

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW081

theorem dist_symm {K : ℕ} (x y : Cell K) : Routes.dist x y = Routes.dist y x := by
  unfold Routes.dist
  congr 1
  funext i
  cases K with
  | zero => simp only [coordDist]; omega
  | succ k => simp only [coordDist, Nat.dist_comm]

theorem rtc_reverse {A : Type*} {r : A → A → Prop}
    (hr : ∀ a b, r a b → r b a) {x y : A} (h : Relation.ReflTransGen r x y) :
    Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact .refl
  | tail h hab ih => exact (Relation.ReflTransGen.single (hr _ _ hab)).trans ih

theorem reaches_refl {K r : ℕ} {B : Set (Cell K)} {x : Cell K} (hx : x ∈ B) :
    reaches r B x x := ⟨hx, hx, .refl⟩

theorem reaches_symm {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (h : reaches r B x y) : reaches r B y x := by
  refine ⟨h.2.1, h.1, ?_⟩
  apply rtc_reverse (h := h.2.2)
  intro a b hab
  exact ⟨hab.2.1, hab.1, hab.2.2.1.symm, by rw [dist_symm]; exact hab.2.2.2⟩

theorem reaches_trans {K r : ℕ} {B : Set (Cell K)} {x y z : Cell K}
    (h : reaches r B x y) (h' : reaches r B y z) : reaches r B x z :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

theorem component_subset {K r : ℕ} {B : Set (Cell K)} {x : Cell K} :
    component r B x ⊆ B := fun _ h => h.2.1

theorem component_eq {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (hy : y ∈ component r B x) : component r B y = component r B x := by
  ext z
  exact ⟨fun hz => reaches_trans hy hz,
    fun hz => reaches_trans (reaches_symm hy) hz⟩

theorem component_connected {K r : ℕ} {B : Set (Cell K)} {x : Cell K} (hx : x ∈ B) :
    connected r (component r B x) := by
  refine ⟨⟨x, reaches_refl hx⟩, ?_⟩
  intro y hy z hz
  refine ⟨hy, hz, ?_⟩
  have lift : ∀ {z}, Relation.ReflTransGen
      (fun a b => a ∈ B ∧ b ∈ B ∧ rangeAdj r a b) x z →
      Relation.ReflTransGen (fun a b => a ∈ component r B x ∧
        b ∈ component r B x ∧ rangeAdj r a b) x z := by
    intro z hp
    induction hp with
    | refl => exact .refl
    | @tail a b hp hab ih =>
      exact ih.tail ⟨⟨hx, hab.1, hp⟩, ⟨hx, hab.2.1, hp.tail hab⟩, hab.2.2⟩
  have hrev := rtc_reverse (h := lift hy.2.2) (fun _ _ hab =>
    ⟨hab.2.1, hab.1, hab.2.2.1.symm, by rw [dist_symm]; exact hab.2.2.2⟩)
  exact hrev.trans (lift hz.2.2)

theorem mem_metComponents {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {C : Set (Cell K)} : C ∈ metComponents B P ↔
      ∃ x ∈ P, x ∈ B ∧ C = component 1 B x := by
  simp only [metComponents, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨x, ⟨hx, hxB⟩, rfl⟩
    exact ⟨x, hx, hxB, rfl⟩
  · rintro ⟨x, hx, hxB, rfl⟩
    exact ⟨x, ⟨hx, hxB⟩, rfl⟩

theorem met_isComponent {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {C : Set (Cell K)} (hC : C ∈ metComponents B P) : isComponent 1 B C := by
  obtain ⟨x, _, hx, rfl⟩ := mem_metComponents.mp hC
  exact ⟨x, hx, rfl⟩

theorem isComponent_subset {K r : ℕ} {B C : Set (Cell K)}
    (hC : isComponent r B C) : C ⊆ B := by
  obtain ⟨x, _, rfl⟩ := hC
  exact component_subset

theorem isComponent_eq {K r : ℕ} {B C : Set (Cell K)} {x : Cell K}
    (hC : isComponent r B C) (hx : x ∈ C) : component r B x = C := by
  obtain ⟨y, _, rfl⟩ := hC
  exact component_eq hx

theorem original_bad_iff {K : ℕ} {B B' : Set (Cell K)} {P : List (Cell K)}
    (heq : metComponents B P = metComponents B' P) {x : Cell K} (hx : x ∈ P) :
    x ∈ B ↔ x ∈ B' := by
  have one : ∀ (D E : Set (Cell K)), metComponents D P = metComponents E P →
      x ∈ D → x ∈ E := by
    intro D E he hd
    have hc : component 1 D x ∈ metComponents E P := by
      rw [← he]
      exact mem_metComponents.mpr ⟨x, hx, hd, rfl⟩
    exact isComponent_subset (met_isComponent hc) (reaches_refl hd)
  exact ⟨one B B' heq, one B' B heq.symm⟩

theorem original_component_eq {K : ℕ} {B B' : Set (Cell K)} {P : List (Cell K)}
    (heq : metComponents B P = metComponents B' P) {x : Cell K}
    (hx : x ∈ P) (hB : x ∈ B) : component 1 B x = component 1 B' x := by
  have hc : component 1 B x ∈ metComponents B' P := by
    rw [← heq]
    exact mem_metComponents.mpr ⟨x, hx, hB, rfl⟩
  exact (isComponent_eq (met_isComponent hc) (reaches_refl hB)).symm

theorem shell_good {B C : Set Vertex} (hC : isComponent 1 B C) : shell C ⊆ Bᶜ := by
  rintro z ⟨hz, y, hy, hdist⟩ hzB
  have hyB := isComponent_subset hC hy
  have hyz : y ≠ z := by
    rintro rfl
    have : Routes.dist y y = 0 := by simp [Routes.dist, coordDist]
    omega
  have hzC : z ∈ C := by
    rw [← isComponent_eq hC hy]
    exact ⟨hyB, hzB, .single ⟨hyB, hzB, hyz, by rw [dist_symm]; omega⟩⟩
  exact hz.1 hzC

def supported (B : Set Vertex) (P : List Vertex) (z : Vertex) : Prop :=
  z ∈ P ∨ ∃ C ∈ metComponents B P, z ∈ shell C

theorem supported_bad {B : Set Vertex} {P : List Vertex} {z : Vertex}
    (hz : supported B P z) (hB : z ∈ B) : z ∈ P := by
  rcases hz with hp | ⟨C, hc, hz⟩
  · exact hp
  · exact (shell_good (met_isComponent hc) hz hB).elim

theorem supported_bad_iff {B B' : Set Vertex} {P : List Vertex}
    (heq : metComponents B P = metComponents B' P) {z : Vertex}
    (hz : supported B P z) : z ∈ B ↔ z ∈ B' := by
  rcases hz with hp | ⟨C, hc, hz⟩
  · exact original_bad_iff heq hp
  · have hB := shell_good (met_isComponent hc) hz
    have hB' := shell_good (met_isComponent (heq ▸ hc)) hz
    exact ⟨fun h => (hB h).elim, fun h => (hB' h).elim⟩

theorem supported_explored {B : Set Vertex} {P : List Vertex} {z : Vertex}
    (hz : supported B P z) : z ∈ explored B P := by
  rcases hz with hp | ⟨C, hc, hz⟩
  · exact Or.inl hp
  · obtain ⟨_, y, hy, hdist⟩ := hz
    exact Or.inr ⟨y, Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hc, hy⟩⟩,
      hdist.le⟩

end SFLean.Full.W.RTW081
