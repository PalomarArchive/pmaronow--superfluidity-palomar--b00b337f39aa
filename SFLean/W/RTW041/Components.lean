module

public import SFLean.W.RTW041.Metrics

@[expose] public section

namespace SFLean.Full.W.RTW041

open SFLean.Full.Routes

theorem reaches_refl {K r : ℕ} {B : Set (Cell K)} {x : Cell K} (hx : x ∈ B) :
    reaches r B x x := ⟨hx, hx, .refl⟩

theorem reaches_trans {K r : ℕ} {B : Set (Cell K)} {x y z : Cell K}
    (hxy : reaches r B x y) (hyz : reaches r B y z) : reaches r B x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem rangeAdj_symm {K r : ℕ} {x y : Cell K} (h : rangeAdj r x y) :
    rangeAdj r y x := ⟨h.1.symm, by rw [dist_symm]; exact h.2⟩

theorem reaches_symm {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (h : reaches r B x y) : reaches r B y x := by
  refine ⟨h.2.1, h.1, ?_⟩
  induction h.2.2 with
  | refl => exact .refl
  | tail hab hbc ih =>
    exact (ih ⟨h.1, hbc.1, hab⟩).head ⟨hbc.2.1, hbc.1, rangeAdj_symm hbc.2.2⟩

theorem reaches_in_component {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (h : reaches r B x y) : reaches r (component r B x) x y := by
  refine ⟨reaches_refl h.1, h, ?_⟩
  induction h.2.2 with
  | refl => exact .refl
  | @tail z w hxz hzw ih =>
    exact (ih ⟨h.1, hzw.1, hxz⟩).tail
      ⟨⟨h.1, hzw.1, hxz⟩, ⟨h.1, hzw.2.1, hxz.tail hzw⟩, hzw.2.2⟩

theorem ComponentPartitionStatement_holds : SFLean.Full.Routes.ComponentPartitionStatement := by
  intro K r B _
  refine ⟨fun x hx => reaches_refl hx, fun x _ y hy => hy.2.1, ?_, ?_⟩
  · intro x _ y hxy
    ext z
    exact ⟨fun hyz => reaches_trans hxy hyz,
      fun hxz => reaches_trans (reaches_symm hxy) hxz⟩
  · intro x hx
    refine ⟨⟨x, reaches_refl hx⟩, ?_⟩
    intro y hy z hz
    exact reaches_trans (reaches_symm (reaches_in_component hy)) (reaches_in_component hz)

def rangeGraph {K : ℕ} (r : ℕ) (B : Set (Cell K)) : SimpleGraph B where
  Adj x y := rangeAdj r x.val y.val
  symm := ⟨fun _ _ h => rangeAdj_symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem reaches_graph {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (h : reaches r B x y) :
    (rangeGraph r B).Reachable ⟨x, h.1⟩ ⟨y, h.2.1⟩ := by
  obtain ⟨hx, hy, h⟩ := h
  induction h with
  | refl => exact .rfl
  | @tail z w hxz hzw ih =>
    exact (ih hzw.1).trans (SimpleGraph.Adj.reachable hzw.2.2)

theorem walk_dist_bound {K r : ℕ} {B : Set (Cell K)}
    {x y : B} (p : (rangeGraph r B).Walk x y) :
    dist x.val y.val ≤ r * p.length := by
  induction p with
  | nil => simp [dist_self]
  | @cons u v w huv p ih =>
    calc
      dist u.val w.val ≤ dist u.val v.val + dist v.val w.val := dist_triangle _ _ _
      _ ≤ r + r * p.length := Nat.add_le_add huv.2 ih
      _ = r * (SimpleGraph.Walk.cons huv p).length := by
        simp [SimpleGraph.Walk.length_cons, Nat.mul_add, Nat.add_comm]

theorem ComponentSpanStatement_holds : SFLean.Full.Routes.ComponentSpanStatement := by
  classical
  intro K r F _ hF x hx y hy
  obtain ⟨p⟩ := reaches_graph (hF.2 x hx y hy)
  let q := p.toPath
  have hlen : q.val.length < F.card := by
    simpa using q.isPath.length_lt
  exact (walk_dist_bound q.val).trans (Nat.mul_le_mul_left r (by omega))

end SFLean.Full.W.RTW041
