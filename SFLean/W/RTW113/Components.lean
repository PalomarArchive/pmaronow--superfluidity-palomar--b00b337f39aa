module

public import SFLean.W.RTW113.Metric

@[expose] public section

namespace SFLean.Full.W.RTW113

open SFLean.Full.Routes

theorem reaches_refl {K r : ℕ} {B : Set (Cell K)} {x : Cell K} (hx : x ∈ B) :
    reaches r B x x := ⟨hx, hx, .refl⟩

theorem reaches_trans {K r : ℕ} {B : Set (Cell K)} {x y z : Cell K}
    (hxy : reaches r B x y) (hyz : reaches r B y z) : reaches r B x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem reaches_symm {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (h : reaches r B x y) : reaches r B y x := by
  rcases h with ⟨hx, hy, hp⟩
  refine ⟨hy, hx, ?_⟩
  clear hy
  induction hp with
  | refl => exact .refl
  | tail hab hbc ih =>
    apply ih.head
    exact ⟨hbc.2.1, hbc.1, hbc.2.2.1.symm,
      by simpa only [cell_dist_comm K] using hbc.2.2.2⟩

theorem reaches_mono {K r s : ℕ} {B V : Set (Cell K)} {x y : Cell K}
    (hBV : B ⊆ V) (hrs : r ≤ s) (h : reaches r B x y) : reaches s V x y := by
  rcases h with ⟨hx, hy, hp⟩
  refine ⟨hBV hx, hBV hy, ?_⟩
  clear hy
  induction hp with
  | refl => exact .refl
  | tail hab hbc ih =>
    exact ih.tail ⟨hBV hbc.1, hBV hbc.2.1, hbc.2.2.1, hbc.2.2.2.trans hrs⟩

theorem reaches_of_dist {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (hx : x ∈ B) (hy : y ∈ B) (h : Routes.dist x y ≤ r) : reaches r B x y := by
  by_cases he : x = y
  · subst y
    exact reaches_refl hx
  · exact ⟨hx, hy, .single ⟨hx, hy, he, h⟩⟩

theorem mem_metComponents_iff {K : ℕ} (B : Set (Cell K)) (P : List (Cell K))
    (C : Set (Cell K)) :
    C ∈ metComponents B P ↔ ∃ x ∈ P, x ∈ B ∧ component 1 B x = C := by
  classical
  simp only [metComponents, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨x, ⟨hp, hb⟩, hc⟩
    exact ⟨x, hp, hb, hc⟩
  · rintro ⟨x, hp, hb, hc⟩
    exact ⟨x, ⟨hp, hb⟩, hc⟩

theorem near_met_subset_explored {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {C : Set (Cell K)} (hc : C ∈ metComponents B P) {x y : Cell K}
    (hy : y ∈ C) (hxy : Routes.dist x y ≤ 1) : x ∈ explored B P := by
  right
  exact ⟨y, Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hc, hy⟩⟩, hxy⟩

theorem component_subset_explored {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {C : Set (Cell K)} (hc : C ∈ metComponents B P) : C ⊆ explored B P := by
  intro y hy
  exact near_met_subset_explored hc hy (by rw [cell_dist_self]; omega)

theorem component_eq_of_agreement {K : ℕ} {B B' : Set (Cell K)}
    {P : List (Cell K)} (hag : ∀ x ∈ explored B P, x ∈ B ↔ x ∈ B')
    {p : Cell K} (hp : p ∈ P) (hb : p ∈ B) :
    component 1 B' p = component 1 B p := by
  have hc : component 1 B p ∈ metComponents B P :=
    (mem_metComponents_iff B P _).mpr ⟨p, hp, hb, rfl⟩
  have hb' : p ∈ B' := (hag p (Or.inl hp)).mp hb
  have back : ∀ y, Relation.ReflTransGen
      (fun a b => a ∈ B' ∧ b ∈ B' ∧ rangeAdj 1 a b) p y → reaches 1 B p y := by
    intro y hpath
    induction hpath with
    | refl => exact reaches_refl hb
    | @tail u v hpu huv ih =>
      have hvE : v ∈ explored B P := near_met_subset_explored hc ih
        (by simpa only [cell_dist_comm K] using huv.2.2.2)
      have hvB : v ∈ B := (hag v hvE).mpr huv.2.1
      exact reaches_trans ih (reaches_of_dist ih.2.1 hvB huv.2.2.2)
  have forward : ∀ y, Relation.ReflTransGen
      (fun a b => a ∈ B ∧ b ∈ B ∧ rangeAdj 1 a b) p y → reaches 1 B' p y := by
    intro y hpath
    induction hpath with
    | refl => exact reaches_refl hb'
    | @tail u v hpu huv ih =>
      have hvC : v ∈ component 1 B p := ⟨hb, huv.2.1, hpu.tail huv⟩
      have hvB' : v ∈ B' := (hag v (component_subset_explored hc hvC)).mp huv.2.1
      exact reaches_trans ih (reaches_of_dist ih.2.1 hvB' huv.2.2.2)
  ext y
  exact ⟨fun hy => back y hy.2.2, fun hy => forward y hy.2.2⟩

theorem metComponents_eq_of_agreement {K : ℕ} {B B' : Set (Cell K)}
    {P : List (Cell K)} (hag : ∀ x ∈ explored B P, x ∈ B ↔ x ∈ B') :
    metComponents B' P = metComponents B P := by
  classical
  ext C
  rw [mem_metComponents_iff, mem_metComponents_iff]
  constructor
  · rintro ⟨p, hp, hb', hc⟩
    have hb := (hag p (Or.inl hp)).mpr hb'
    exact ⟨p, hp, hb, (component_eq_of_agreement hag hp hb).symm.trans hc⟩
  · rintro ⟨p, hp, hb, hc⟩
    have hb' := (hag p (Or.inl hp)).mp hb
    exact ⟨p, hp, hb', (component_eq_of_agreement hag hp hb).trans hc⟩

theorem router_eq_of_agreement {K : ℕ} {B B' : Set (Cell K)}
    {P : List (Cell K)} {r : Set (Cell K) → Option (List (Cell K))}
    (hr : componentLocal P r) (hag : ∀ x ∈ explored B P, x ∈ B ↔ x ∈ B') :
    r B' = r B := hr.2.1 B' B (metComponents_eq_of_agreement hag)

theorem explored_reaches {K Rc : ℕ} {B V : Set (Cell K)} {P : List (Cell K)}
    (hBV : B ⊆ V) (hRc : 1 ≤ Rc) {x : Cell K}
    (hx : x ∈ explored B P) (hxV : x ∈ V) :
    ∃ p ∈ P, reaches Rc V x p := by
  rcases hx with hxP | ⟨y, hy, hxy⟩
  · exact ⟨x, hxP, reaches_refl hxV⟩
  · rcases Set.mem_iUnion.mp hy with ⟨C, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨hc, hyC⟩
    rcases (mem_metComponents_iff B P C).mp hc with ⟨p, hp, hpB, rfl⟩
    have hyp : reaches Rc V y p := reaches_symm (reaches_mono hBV hRc hyC)
    exact ⟨p, hp, reaches_trans (reaches_of_dist hxV hyp.1 (hxy.trans hRc)) hyp⟩

theorem near_explored_component {K Rc : ℕ} {B V : Set (Cell K)}
    {P : List (Cell K)} (hBV : B ⊆ V) (hRc : 2 ≤ Rc) {x y : Cell K}
    (hxV : x ∈ V) (hy : y ∈ explored B P) (hxy : Routes.dist x y ≤ 1) :
    ∃ z ∈ component Rc V x, z ∈ near Rc (cells P) := by
  rcases hy with hyP | ⟨z, hz, hyz⟩
  · exact ⟨x, reaches_refl hxV, y, hyP, hxy.trans (by omega)⟩
  · rcases Set.mem_iUnion.mp hz with ⟨C, hz⟩
    rcases Set.mem_iUnion.mp hz with ⟨hc, hzC⟩
    rcases (mem_metComponents_iff B P C).mp hc with ⟨p, hp, hpB, rfl⟩
    have hzp : reaches Rc V z p := reaches_symm
      (reaches_mono hBV (by omega) hzC)
    have hxz : Routes.dist x z ≤ Rc :=
      (cell_dist_triangle K x y z).trans (by omega)
    exact ⟨p, reaches_trans (reaches_of_dist hxV hzp.1 hxz) hzp,
      p, hp, by rw [cell_dist_self]; omega⟩

theorem localize_explored_near_output {K Rc : ℕ} {V : Finset (Cell K)}
    {B B' : Set (Cell K)} {P Q : List (Cell K)}
    {s : Set (Cell K) → Option (List (Cell K))}
    (hBV : B ⊆ V) (hB'V : B' ⊆ V) (hs : componentLocal Q s)
    (hRc : 2 ≤ Rc) {x : Cell K} (hx : x ∈ explored B P) (hxV : x ∈ V)
    (hxNear : x ∈ near 1 (outputCells (s B'))) : x ∈ shared Rc V P Q := by
  classical
  rcases explored_reaches (Rc := Rc) hBV (by omega) hx hxV with ⟨p, hp, hxp⟩
  rcases hxNear with ⟨y, hy, hxy⟩
  refine Finset.mem_filter.mpr ⟨hxV, ⟨p, hxp, p, hp, ?_⟩, ?_⟩
  · rw [cell_dist_self]
    omega
  · exact near_explored_component hB'V hRc hxV (hs.2.2 B' hy) hxy

theorem shared_comm {K : ℕ} (Rc : ℕ) (V : Finset (Cell K)) (P Q : List (Cell K)) :
    shared Rc V P Q = shared Rc V Q P := by
  classical
  ext x
  simp only [shared, Finset.mem_filter, and_comm]

end SFLean.Full.W.RTW113
