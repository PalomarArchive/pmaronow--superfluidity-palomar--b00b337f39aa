module

public import SFLean.Full.Routes.RouterNodes

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW074
open SFLean.Full.Routes

theorem dist_symm {K : ℕ} (x y : Cell K) : dist x y = dist y x := by
  unfold SFLean.Full.Routes.dist
  congr 1
  funext i
  cases K with
  | zero =>
    simp only [coordDist]
    change ((x.coord i : ℤ) - (y.coord i : ℤ)).natAbs =
      ((y.coord i : ℤ) - (x.coord i : ℤ)).natAbs
    omega
  | succ k => simp only [coordDist, Nat.dist_comm]

theorem rangeAdj_symm {K : ℕ} {r : ℕ} {x y : Cell K}
    (h : rangeAdj r x y) : rangeAdj r y x :=
  ⟨h.1.symm, by simpa only [dist_symm] using h.2⟩

theorem component_self {K : ℕ} {r : ℕ} {B : Set (Cell K)} {x : Cell K}
    (hx : x ∈ B) : x ∈ component r B x :=
  ⟨hx, hx, .refl⟩

theorem component_subset {K : ℕ} (r : ℕ) (B : Set (Cell K)) (x : Cell K) :
    component r B x ⊆ B := fun _ h => h.2.1

theorem reaches_symm {K : ℕ} {r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (h : reaches r B x y) : reaches r B y x := by
  have hp := h.2.2
  refine ⟨h.2.1, h.1, ?_⟩
  clear h
  induction hp with
  | refl => exact .refl
  | tail hab hbc ih => exact ih.head ⟨hbc.2.1, hbc.1, rangeAdj_symm hbc.2.2⟩

theorem component_eq_of_mem {K : ℕ} {r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (hy : y ∈ component r B x) : component r B y = component r B x := by
  ext z
  constructor
  · intro hz
    exact ⟨hy.1, hz.2.1, hy.2.2.trans hz.2.2⟩
  · intro hz
    exact ⟨hy.2.1, hz.2.1, (reaches_symm hy).2.2.trans hz.2.2⟩

theorem component_closed {K : ℕ} {r : ℕ} {B : Set (Cell K)} {x y z : Cell K}
    (hy : y ∈ component r B x) (hz : z ∈ B) (hyz : rangeAdj r y z) :
    z ∈ component r B x :=
  ⟨hy.1, hz, hy.2.2.tail ⟨hy.2.1, hz, hyz⟩⟩

theorem component_neighbor {K : ℕ} {r : ℕ} {B C : Set (Cell K)}
    (hC : isComponent r B C) {x y : Cell K} (hy : y ∈ C) (hx : x ∈ B)
    (hxy : dist x y ≤ r) : x ∈ C := by
  obtain ⟨z, _, rfl⟩ := hC
  by_cases heq : x = y
  · simpa only [heq] using hy
  · exact component_closed hy hx ⟨Ne.symm heq, by simpa only [dist_symm] using hxy⟩

theorem metComponents_mem {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {C : Set (Cell K)} : C ∈ metComponents B P ↔
      ∃ x ∈ P, x ∈ B ∧ component 1 B x = C := by
  simp only [metComponents, List.mem_toFinset, List.mem_map, List.mem_filter]
  aesop

theorem met_component {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {x : Cell K} (hxP : x ∈ P) (hxB : x ∈ B) :
    component 1 B x ∈ metComponents B P :=
  metComponents_mem.mpr ⟨x, hxP, hxB, rfl⟩

theorem met_isComponent {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {C : Set (Cell K)} (hC : C ∈ metComponents B P) : isComponent 1 B C := by
  obtain ⟨x, _, hxB, rfl⟩ := metComponents_mem.mp hC
  exact ⟨x, hxB, rfl⟩

theorem met_subset {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {C : Set (Cell K)} (hC : C ∈ metComponents B P) : C ⊆ B := by
  obtain ⟨x, _, _, rfl⟩ := metComponents_mem.mp hC
  exact component_subset 1 B x

theorem met_eq_membership {K : ℕ} {B B' : Set (Cell K)} {P : List (Cell K)}
    (h : metComponents B P = metComponents B' P) {x : Cell K} (hx : x ∈ P) :
    x ∈ B ↔ x ∈ B' := by
  constructor
  · intro hxB
    exact met_subset (h ▸ met_component hx hxB) (component_self hxB)
  · intro hxB
    exact met_subset (h.symm ▸ met_component hx hxB) (component_self hxB)

theorem met_eq_explored_membership {K : ℕ} {B B' : Set (Cell K)}
    {P : List (Cell K)} (h : metComponents B P = metComponents B' P)
    {x : Cell K} (hx : x ∈ explored B P) : x ∈ B ↔ x ∈ B' := by
  rcases hx with hx | ⟨y, hy, hxy⟩
  · exact met_eq_membership h hx
  · obtain ⟨C, hC, hyC⟩ := Set.mem_iUnion₂.mp hy
    have hC' : C ∈ metComponents B' P := h ▸ hC
    constructor
    · intro hxB
      exact met_subset hC' (component_neighbor (met_isComponent hC) hyC hxB hxy)
    · intro hxB
      exact met_subset hC (component_neighbor (met_isComponent hC') hyC hxB hxy)

theorem windingPass_eq {K : ℕ} {ω : WindingSeed K} {B B' : Set (Cell K)}
    (h : metComponents B (winding K ω) = metComponents B' (winding K ω)) :
    windingPass K B ω ↔ windingPass K B' ω := by
  simp only [windingPass, windingSizeOK, windingFillOK, h]

theorem windingRouter_eq_of_reject {K : ℕ} {ω : WindingSeed K}
    {B B' : Set (Cell K)}
    (h : metComponents B (winding K ω) = metComponents B' (winding K ω))
    (hB : ¬ windingPass K B ω) : windingRouter K B ω = windingRouter K B' ω := by
  have hB' : ¬ windingPass K B' ω := fun hp => hB ((windingPass_eq h).mpr hp)
  unfold windingRouter
  simp only [windingPass] at hB hB'
  simp [hB, hB']

theorem shell_good {B C : Set Vertex} (hC : isComponent 1 B C) : shell C ⊆ Bᶜ := by
  intro x hx hxB
  obtain ⟨hxext, y, hyC, hxy⟩ := hx
  exact hxext.1 (component_neighbor hC hyC hxB hxy.le)

end SFLean.Full.W.RTW074
