module

public import SFLean.W.RTW111.Metric
public import SFLean.Full.Routes.GeometryNodes

@[expose] public section

namespace SFLean.Full.W.RTW111

open SFLean.Full.Routes

theorem reaches_refl {K r : ℕ} {B : Set (Cell K)} {x : Cell K} (hx : x ∈ B) :
    reaches r B x x := ⟨hx, hx, .refl⟩

theorem reaches_trans {K r : ℕ} {B : Set (Cell K)} {x y z : Cell K}
    (hxy : reaches r B x y) (hyz : reaches r B y z) : reaches r B x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem reaches_mono {K r t : ℕ} {B V : Set (Cell K)} {x y : Cell K}
    (hrt : r ≤ t) (hBV : B ⊆ V) (hxy : reaches r B x y) : reaches t V x y := by
  refine ⟨hBV hxy.1, hBV hxy.2.1, Relation.ReflTransGen.mono ?_ _ _ hxy.2.2⟩
  intro a b hab
  exact ⟨hBV hab.1, hBV hab.2.1, hab.2.2.1, hab.2.2.2.trans hrt⟩

theorem reaches_reverse {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (hxy : reaches r B x y) : reaches r B y x := by
  obtain ⟨hx, hy, hp⟩ := hxy
  refine ⟨hy, hx, ?_⟩
  clear hx hy
  induction hp with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    exact ih.head ⟨hbc.2.1, hbc.1, hbc.2.2.1.symm,
      by rw [distance_symm]; exact hbc.2.2.2⟩

theorem reaches_of_distance {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : dist x y ≤ r) : reaches r B x y := by
  by_cases h : x = y
  · subst y
    exact reaches_refl hx
  · exact ⟨hx, hy, .single ⟨hx, hy, h, hxy⟩⟩

theorem mem_metComponents {K : ℕ} (B : Set (Cell K)) (P : List (Cell K))
    (C : Set (Cell K)) :
    C ∈ metComponents B P ↔ ∃ a ∈ P, a ∈ B ∧ C = component 1 B a := by
  classical
  simp only [metComponents, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨ha, hB⟩, he⟩
    exact ⟨a, ha, hB, he.symm⟩
  · rintro ⟨a, ha, hB, rfl⟩
    exact ⟨a, ⟨ha, hB⟩, rfl⟩

theorem mem_explored {K : ℕ} (B : Set (Cell K)) (P : List (Cell K)) (x : Cell K) :
    x ∈ explored B P ↔ x ∈ P ∨
      ∃ a ∈ P, ∃ y, reaches 1 B a y ∧ dist x y ≤ 1 := by
  constructor
  · rintro (hx | ⟨y, hy, hxy⟩)
    · exact Or.inl hx
    · obtain ⟨C, hC, hyC⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨a, ha, _, rfl⟩ := (mem_metComponents B P C).mp hC
      exact Or.inr ⟨a, ha, y, hyC, hxy⟩
  · rintro (hx | ⟨a, ha, y, hay, hxy⟩)
    · exact Or.inl hx
    · refine Or.inr ⟨y, ?_, hxy⟩
      exact Set.mem_iUnion₂.mpr ⟨component 1 B a,
        (mem_metComponents B P _).mpr ⟨a, ha, hay.1, rfl⟩, hay⟩

theorem reached_explored {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {a x : Cell K} (ha : a ∈ P) (hax : reaches 1 B a x) : x ∈ explored B P :=
  (mem_explored B P x).mpr (Or.inr ⟨a, ha, x, hax, by rw [distance_self]; omega⟩)

theorem reaches_agreement {K : ℕ} {P : List (Cell K)} {B B' : Set (Cell K)}
    (hag : ∀ x ∈ explored B P, x ∈ B ↔ x ∈ B') {a y : Cell K} (ha : a ∈ P) :
    reaches 1 B a y ↔ reaches 1 B' a y := by
  have hag_a := hag a (Or.inl ha)
  constructor
  · rintro ⟨haB, hyB, hpath⟩
    have haB' := hag_a.mp haB
    clear hyB
    induction hpath with
    | refl => exact reaches_refl haB'
    | @tail b c hab hbc ih =>
      have hac : reaches 1 B a c := ⟨haB, hbc.2.1, hab.tail hbc⟩
      have hcB' := (hag c (reached_explored ha hac)).mp hbc.2.1
      exact ⟨haB', hcB', ih.2.2.tail ⟨ih.2.1, hcB', hbc.2.2⟩⟩
  · rintro ⟨haB', hyB', hpath⟩
    have haB := hag_a.mpr haB'
    clear hyB'
    induction hpath with
    | refl => exact reaches_refl haB
    | @tail b c _ hbc ih =>
      have hcE : c ∈ explored B P := (mem_explored B P c).mpr
        (Or.inr ⟨a, ha, b, ih, by rw [distance_symm]; exact hbc.2.2.2⟩)
      have hcB := (hag c hcE).mpr hbc.2.1
      exact ⟨haB, hcB, ih.2.2.tail ⟨ih.2.1, hcB, hbc.2.2⟩⟩

theorem metComponents_agreement {K : ℕ} {P : List (Cell K)} {B B' : Set (Cell K)}
    (hag : ∀ x ∈ explored B P, x ∈ B ↔ x ∈ B') :
    metComponents B' P = metComponents B P := by
  classical
  apply Finset.ext
  intro C
  rw [mem_metComponents, mem_metComponents]
  have hcomp : ∀ a ∈ P, component 1 B' a = component 1 B a := by
    intro a ha
    exact Set.ext fun y => (reaches_agreement hag ha).symm
  constructor
  · rintro ⟨a, ha, hB', hC⟩
    exact ⟨a, ha, (hag a (Or.inl ha)).mpr hB', hC.trans (hcomp a ha)⟩
  · rintro ⟨a, ha, hB, hC⟩
    exact ⟨a, ha, (hag a (Or.inl ha)).mp hB, hC.trans (hcomp a ha).symm⟩

theorem explored_agreement : ExploredAgreementStatement := by
  intro K P B B' _ _ hag
  have hm := metComponents_agreement hag
  exact ⟨hm, by rw [explored, hm, ← explored]⟩

end SFLean.Full.W.RTW111
