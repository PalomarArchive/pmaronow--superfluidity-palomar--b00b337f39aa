module

public import SFLean.W.RTW114.Metric

@[expose] public section

namespace SFLean.Full.W.RTW114

open SFLean.Full.Routes
open scoped Classical

theorem reaches_refl {K r : ℕ} {B : Set (Cell K)} {x : Cell K} (hx : x ∈ B) :
    reaches r B x x := ⟨hx, hx, .refl⟩

theorem reaches_trans {K r : ℕ} {B : Set (Cell K)} {x y z : Cell K}
    (hxy : reaches r B x y) (hyz : reaches r B y z) : reaches r B x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem reaches_symm {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (hxy : reaches r B x y) : reaches r B y x := by
  rcases hxy with ⟨hx, hy, hp⟩
  refine ⟨hy, hx, ?_⟩
  clear hy
  induction hp with
  | refl => exact .refl
  | tail _ h ih =>
      exact ih.head ⟨h.2.1, h.1, h.2.2.1.symm, (dist_symm _ _).trans_le h.2.2.2⟩

theorem reaches_mono {K r t : ℕ} {B D : Set (Cell K)} {x y : Cell K}
    (hBD : B ⊆ D) (hrt : r ≤ t) (hxy : reaches r B x y) : reaches t D x y := by
  refine ⟨hBD hxy.1, hBD hxy.2.1, Relation.ReflTransGen.mono ?_ _ _ hxy.2.2⟩
  intro a b h
  exact ⟨hBD h.1, hBD h.2.1, h.2.2.1, h.2.2.2.trans hrt⟩

theorem reaches_of_dist {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : dist x y ≤ r) : reaches r B x y := by
  by_cases h : x = y
  · subst y
    exact reaches_refl hx
  · exact ⟨hx, hy, .single ⟨hx, hy, h, hxy⟩⟩

theorem mem_metComponents_iff {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {C : Set (Cell K)} : C ∈ metComponents B P ↔
      ∃ x ∈ P, x ∈ B ∧ component 1 B x = C := by
  simp [metComponents, and_assoc]

theorem near_component_subset_explored {K : ℕ} {B : Set (Cell K)}
    {P : List (Cell K)} {x : Cell K} (hxP : x ∈ P) (hxB : x ∈ B) :
    near 1 (component 1 B x) ⊆ explored B P := by
  rintro y ⟨z, hz, hyz⟩
  apply Or.inr
  refine ⟨z, ?_, hyz⟩
  exact Set.mem_iUnion.mpr ⟨component 1 B x, Set.mem_iUnion.mpr
    ⟨mem_metComponents_iff.mpr ⟨x, hxP, hxB, rfl⟩, hz⟩⟩

theorem component_subset_explored {K : ℕ} {B : Set (Cell K)}
    {P : List (Cell K)} {x : Cell K} (hxP : x ∈ P) (hxB : x ∈ B) :
    component 1 B x ⊆ explored B P := by
  intro y hy
  exact near_component_subset_explored hxP hxB ⟨y, hy, by simp [dist_self]⟩

theorem component_eq_of_explored_agreement {K : ℕ} {B D : Set (Cell K)}
    {P : List (Cell K)} (h : ∀ x ∈ explored B P, x ∈ B ↔ x ∈ D)
    {x : Cell K} (hxP : x ∈ P) (hxB : x ∈ B) :
    component 1 B x = component 1 D x := by
  have hxD : x ∈ D := (h x (Or.inl hxP)).mp hxB
  have hsub : component 1 B x ⊆ D := by
    intro y hy
    exact (h y (component_subset_explored hxP hxB hy)).mp hy.2.1
  apply Set.Subset.antisymm
  · intro y hy
    refine ⟨hxD, hsub hy, ?_⟩
    have hp := hy.2.2
    clear hy
    induction hp with
    | refl => exact .refl
    | tail hp he ih =>
        exact ih.tail ⟨hsub ⟨hxB, he.1, hp⟩,
          hsub ⟨hxB, he.2.1, hp.tail he⟩, he.2.2⟩
  · intro y hy
    have hp := hy.2.2
    clear hy
    change reaches 1 B x y
    induction hp with
    | refl => exact reaches_refl hxB
    | tail _ he ih =>
        have hv : _ ∈ explored B P := near_component_subset_explored hxP hxB
          ⟨_, ih, (dist_symm _ _).trans_le he.2.2.2⟩
        have hvB := (h _ hv).mpr he.2.1
        exact ⟨hxB, hvB, ih.2.2.tail ⟨ih.2.1, hvB, he.2.2⟩⟩

theorem metComponents_eq_of_explored_agreement {K : ℕ} {B D : Set (Cell K)}
    {P : List (Cell K)} (h : ∀ x ∈ explored B P, x ∈ B ↔ x ∈ D) :
    metComponents D P = metComponents B P := by
  ext C
  simp only [mem_metComponents_iff]
  constructor
  · rintro ⟨x, hxP, hxD, rfl⟩
    have hxB := (h x (Or.inl hxP)).mpr hxD
    exact ⟨x, hxP, hxB, component_eq_of_explored_agreement h hxP hxB⟩
  · rintro ⟨x, hxP, hxB, rfl⟩
    exact ⟨x, hxP, (h x (Or.inl hxP)).mp hxB,
      (component_eq_of_explored_agreement h hxP hxB).symm⟩

theorem mem_explored_iff {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {x : Cell K} : x ∈ explored B P ↔ x ∈ P ∨
      ∃ a ∈ P, a ∈ B ∧ ∃ y ∈ component 1 B a, dist x y ≤ 1 := by
  constructor
  · rintro (hx | ⟨y, hy, hxy⟩)
    · exact Or.inl hx
    · simp only [Set.mem_iUnion] at hy
      obtain ⟨C, hCm, hyC⟩ := hy
      obtain ⟨a, haP, haB, rfl⟩ := mem_metComponents_iff.mp hCm
      exact Or.inr ⟨a, haP, haB, y, hyC, hxy⟩
  · rintro (hx | ⟨a, haP, haB, y, hy, hxy⟩)
    · exact Or.inl hx
    · exact near_component_subset_explored haP haB ⟨y, hy, hxy⟩

end SFLean.Full.W.RTW114
