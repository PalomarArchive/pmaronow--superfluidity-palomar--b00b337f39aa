module

public import SFLean.W.RTW001.MetricDictionary

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW001

open SFLean.Full.Routes

theorem fieldGraph_adj_iff {K Rc : ℕ} (V : Finset (Cell K)) (x y : V) :
    (SFLean.Surgery.fieldGraph (surgeryGeom K) Rc V).Adj x y ↔
      rangeAdj Rc (x : Cell K) (y : Cell K) := by
  constructor
  · intro h
    exact ⟨fun he => h.1 (Subtype.ext he), h.2.1.2⟩
  · intro h
    have hpos : 0 < dist (x : Cell K) (y : Cell K) :=
      Nat.pos_of_ne_zero (fun hz => h.1 ((concrete_dist_zero_iff _ _).mp hz))
    refine ⟨fun he => h.1 (congrArg Subtype.val he), ⟨hpos, h.2⟩, ?_⟩
    change 0 < dist (y : Cell K) (x : Cell K) ∧ dist (y : Cell K) (x : Cell K) ≤ Rc
    rw [concrete_dist_symm (y : Cell K) (x : Cell K)]
    exact ⟨hpos, h.2⟩

theorem fieldGraph_reachable_iff {K Rc : ℕ} (V : Finset (Cell K)) (x y : V) :
    (SFLean.Surgery.fieldGraph (surgeryGeom K) Rc V).Reachable x y ↔
      reaches Rc (V : Set (Cell K)) (x : Cell K) (y : Cell K) := by
  constructor
  · intro h
    refine ⟨x.property, y.property, ?_⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact .refl
    | @tail b c hab hbc ih =>
      exact ih.tail ⟨b.property, c.property, (fieldGraph_adj_iff V b c).mp hbc⟩
  · intro h
    have lift_path : ∀ {a b : Cell K},
        Relation.ReflTransGen
          (fun u v => u ∈ (V : Set (Cell K)) ∧ v ∈ (V : Set (Cell K)) ∧ rangeAdj Rc u v)
          a b → ∀ (ha : a ∈ V) (hb : b ∈ V),
        (SFLean.Surgery.fieldGraph (surgeryGeom K) Rc V).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl => intro ha hb; exact SimpleGraph.Reachable.rfl
      | @tail b c hab hbc ih =>
        intro ha hc
        exact (ih ha hbc.1).trans
          (SimpleGraph.Adj.reachable ((fieldGraph_adj_iff V ⟨b, hbc.1⟩ ⟨c, hc⟩).mpr hbc.2.2))
    exact lift_path h.2.2 x.property y.property

theorem fieldGraph_approaches_iff {K Rc : ℕ} (V : Finset (Cell K))
    (x : V) (P : List (Cell K)) :
    (∃ w : V, (SFLean.Surgery.fieldGraph (surgeryGeom K) Rc V).Reachable x w ∧
      ∃ z ∈ P, dist (w : Cell K) z ≤ Rc) ↔
    ∃ y ∈ component Rc (V : Set (Cell K)) (x : Cell K), y ∈ near Rc (cells P) := by
  constructor
  · rintro ⟨w, hw, z, hz, hd⟩
    exact ⟨w, (fieldGraph_reachable_iff V x w).mp hw, z, hz, hd⟩
  · rintro ⟨w, hw, z, hz, hd⟩
    exact ⟨⟨w, hw.2.1⟩, (fieldGraph_reachable_iff V x ⟨w, hw.2.1⟩).mpr hw, z, hz, hd⟩

theorem AstarDictionaryStatement_holds : SFLean.Full.Routes.AstarDictionaryStatement := by
  intro K Ω walk router Rc V ω ω' _ _
  unfold SFLean.Surgery.Astar overlap
  congr 1
  ext x
  simp only [shared, Finset.mem_filter]
  constructor
  · rintro ⟨hx, hx', hP, hQ⟩
    exact ⟨hx, (fieldGraph_approaches_iff V ⟨x, hx'⟩ (walk ω)).mp hP,
      (fieldGraph_approaches_iff V ⟨x, hx'⟩ (walk ω')).mp hQ⟩
  · rintro ⟨hx, hP, hQ⟩
    exact ⟨hx, hx, (fieldGraph_approaches_iff V ⟨x, hx⟩ (walk ω)).mpr hP,
      (fieldGraph_approaches_iff V ⟨x, hx⟩ (walk ω')).mpr hQ⟩

end SFLean.Full.W.RTW001
