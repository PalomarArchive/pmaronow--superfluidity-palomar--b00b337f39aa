module

public import SFLean.W.RTW112.Metric

@[expose] public section

namespace SFLean.Full.W.RTW112

open SFLean.Full.Routes

variable {K : ℕ}

theorem reaches_refl {r : ℕ} {B : Set (Cell K)} {x : Cell K} (hx : x ∈ B) :
    reaches r B x x :=
  ⟨hx, hx, Relation.ReflTransGen.refl⟩

theorem reaches_trans {r : ℕ} {B : Set (Cell K)} {x y z : Cell K}
    (hxy : reaches r B x y) (hyz : reaches r B y z) : reaches r B x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem reaches_symm {r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (hxy : reaches r B x y) : reaches r B y x := by
  refine ⟨hxy.2.1, hxy.1, ?_⟩
  refine Relation.ReflTransGen.mono ?_ _ _ (Relation.ReflTransGen.swap _ _ hxy.2.2)
  intro a b hab
  exact ⟨hab.2.1, hab.1, hab.2.2.1.symm, (dist_comm a b).trans_le hab.2.2.2⟩

theorem reaches_mono {r t : ℕ} {B C : Set (Cell K)} {x y : Cell K}
    (hBC : B ⊆ C) (hrt : r ≤ t) (hxy : reaches r B x y) : reaches t C x y := by
  refine ⟨hBC hxy.1, hBC hxy.2.1, ?_⟩
  refine Relation.ReflTransGen.mono ?_ _ _ hxy.2.2
  intro a b hab
  exact ⟨hBC hab.1, hBC hab.2.1, hab.2.2.1, hab.2.2.2.trans hrt⟩

theorem reaches_of_dist {r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : dist x y ≤ r) : reaches r B x y := by
  by_cases h : x = y
  · subst y
    exact reaches_refl hx
  · exact ⟨hx, hy, Relation.ReflTransGen.single ⟨hx, hy, h, hxy⟩⟩

theorem mem_met_iff {P : List (Cell K)} {B C : Set (Cell K)} :
    C ∈ metComponents B P ↔ ∃ a ∈ P, a ∈ B ∧ C = component 1 B a := by
  classical
  simp only [metComponents, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨haP, haB⟩, h⟩
    exact ⟨a, haP, haB, h.symm⟩
  · rintro ⟨a, haP, haB, h⟩
    exact ⟨a, ⟨haP, haB⟩, h.symm⟩

theorem component_near_explored {P : List (Cell K)} {B : Set (Cell K)}
    {a x : Cell K} (haP : a ∈ P) (haB : a ∈ B)
    (hx : x ∈ near 1 (component 1 B a)) : x ∈ explored B P := by
  rcases hx with ⟨y, hy, hxy⟩
  refine Or.inr ⟨y, ?_, hxy⟩
  exact Set.mem_iUnion_of_mem (component 1 B a)
    (Set.mem_iUnion_of_mem (mem_met_iff.mpr ⟨a, haP, haB, rfl⟩) hy)

theorem component_explored {P : List (Cell K)} {B : Set (Cell K)} {a x : Cell K}
    (haP : a ∈ P) (haB : a ∈ B) (hx : x ∈ component 1 B a) :
    x ∈ explored B P :=
  component_near_explored haP haB ⟨x, hx, by rw [dist_self]; omega⟩

theorem component_eq_of_agreement {P : List (Cell K)} {B B' : Set (Cell K)}
    {a : Cell K} (haP : a ∈ P) (haB : a ∈ B)
    (heq : ∀ x ∈ explored B P, x ∈ B ↔ x ∈ B') :
    component 1 B' a = component 1 B a := by
  have htransfer : ∀ x, reaches 1 B a x → x ∈ B' := fun x hx =>
    (heq x (component_explored haP haB hx)).mp hx.2.1
  have haB' : a ∈ B' := htransfer a (reaches_refl haB)
  ext y
  constructor
  · intro hy
    change reaches 1 B a y
    have hpath := hy.2.2
    clear hy
    induction hpath with
    | refl => exact reaches_refl haB
    | @tail u v hau huv ih =>
        have hvE : v ∈ explored B P := component_near_explored haP haB
          ⟨u, ih, (dist_comm v u).trans_le huv.2.2.2⟩
        exact reaches_trans ih (reaches_of_dist ih.2.1
          ((heq v hvE).mpr huv.2.1) huv.2.2.2)
  · intro hy
    have hyB' := htransfer y hy
    have hpath := hy.2.2
    clear hy
    refine ⟨haB', hyB', ?_⟩
    clear hyB'
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v hau huv ih =>
        exact ih.tail ⟨htransfer u ⟨haB, huv.1, hau⟩,
          htransfer v ⟨haB, huv.2.1, hau.tail huv⟩, huv.2.2⟩

theorem met_eq_of_agreement {P : List (Cell K)} {B B' : Set (Cell K)}
    (heq : ∀ x ∈ explored B P, x ∈ B ↔ x ∈ B') :
    metComponents B' P = metComponents B P := by
  classical
  ext C
  rw [mem_met_iff, mem_met_iff]
  constructor
  · rintro ⟨a, haP, haB', hC⟩
    have haB : a ∈ B := (heq a (Or.inl haP)).mpr haB'
    exact ⟨a, haP, haB, hC.trans (component_eq_of_agreement haP haB heq)⟩
  · rintro ⟨a, haP, haB, hC⟩
    exact ⟨a, haP, (heq a (Or.inl haP)).mp haB,
      hC.trans (component_eq_of_agreement haP haB heq).symm⟩

end SFLean.Full.W.RTW112
