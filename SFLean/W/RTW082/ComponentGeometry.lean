module

public import SFLean.W.RTW082.TraceCounting

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW082
open SFLean.Full.Routes

theorem reverse_reach {α : Type*} (R : α → α → Prop) (hs : ∀ ⦃a b⦄, R a b → R b a) {a b : α}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.head (hs hab)

theorem reaches_symm {K : ℕ} {B : Set (Cell K)} {x y : Cell K} (h : reaches 1 B x y) :
    reaches 1 B y x := by
  refine ⟨h.2.1, h.1, reverse_reach _ ?_ h.2.2⟩
  rintro a b ⟨ha, hb, hab⟩
  exact ⟨hb, ha, hab.1.symm, by rw [cell_dist_symm]; exact hab.2⟩

theorem component_eq_of_mem {K : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (hy : y ∈ component 1 B x) : component 1 B y = component 1 B x := by
  ext z
  constructor
  · intro hz
    exact ⟨hy.1, hz.2.1, hy.2.2.trans hz.2.2⟩
  · intro hz
    exact ⟨hy.2.1, hz.2.1, (reaches_symm hy).2.2.trans hz.2.2⟩

theorem component_connected {K : ℕ} (B : Set (Cell K)) (x : Cell K) (hx : x ∈ B) :
    connected 1 (component 1 B x) := by
  have hr (y : Cell K) (hy : y ∈ component 1 B x) :
      Relation.ReflTransGen (fun a b => a ∈ component 1 B x ∧
        b ∈ component 1 B x ∧ rangeAdj 1 a b) x y := by
    induction hy.2.2 with
    | refl => exact .refl
    | @tail u v hxu huv ih =>
      have hu : u ∈ component 1 B x := ⟨hx, huv.1, hxu⟩
      exact (ih hu).tail ⟨hu, component_step hu huv.2.1 huv.2.2, huv.2.2⟩
  refine ⟨⟨x, component_refl hx⟩, ?_⟩
  intro y hy z hz
  refine ⟨hy, hz, (reverse_reach _ ?_ (hr y hy)).trans (hr z hz)⟩
  rintro u v ⟨hu, hv, huv⟩
  exact ⟨hv, hu, huv.1.symm, by rw [cell_dist_symm]; exact huv.2⟩

theorem met_component_root {K : ℕ} (B : Set (Cell K)) (P : List (Cell K))
    (C : Set (Cell K)) (hC : C ∈ metComponents B P) : ∃ x ∈ B, C = component 1 B x := by
  simp only [metComponents, List.mem_toFinset, List.mem_map, List.mem_filter] at hC
  obtain ⟨x, ⟨_, hx⟩, heq⟩ := hC
  exact ⟨x, by simpa using hx, heq.symm⟩

end SFLean.Full.W.RTW082
