module

public import SFLean.W.RTW082.Neighbors
public import SFLean.W.RTW082.Traces
public import SFLean.Full.Routes.GeometryNodes

@[expose] public section

noncomputable section
open scoped BigOperators Classical
namespace SFLean.Full.W.RTW082
open SFLean.Full.Routes

def traceLists {K : ℕ} : ℕ → Cell K → Finset (List (Cell K))
  | 0, x => {[x]}
  | n+1, x => (neighbors x).biUnion fun y => (traceLists n y).image (List.cons x)

theorem traceLists_card {K : ℕ} (n : ℕ) (x : Cell K) :
    (traceLists n x).card ≤ 27^n := by
  induction n generalizing x with
  | zero => simp [traceLists]
  | succ n ih =>
    calc
      _ ≤ ∑ y ∈ neighbors x, ((traceLists n y).image (List.cons x)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ y ∈ neighbors x, 27^n :=
        Finset.sum_le_sum fun y _ => Finset.card_image_le.trans (ih y)
      _ = (neighbors x).card * 27^n := by simp
      _ ≤ 27 * 27^n := Nat.mul_le_mul_right _ (neighbors_card x)
      _ = _ := by rw [pow_succ]; omega

theorem mem_traceLists {K : ℕ} (n : ℕ) (x : Cell K) (W : List (Cell K))
    (hlen : W.length = n+1) (hhead : W.head? = some x) (hchain : W.IsChain localAdj) :
    W ∈ traceLists n x := by
  induction n generalizing x W with
  | zero =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hax : a = x := Option.some.inj hhead
    subst a
    exact Finset.mem_singleton_self [x]
  | succ n ih =>
    cases W with
    | nil => simp at hlen
    | cons a T =>
      have hax : a = x := Option.some.inj hhead
      subst a
      cases T with
      | nil => simp at hlen
      | cons b T =>
        have hboth : localAdj x b ∧ (b :: T).IsChain (@localAdj K) :=
          List.isChain_cons_cons.mp hchain
        have hmem : b :: T ∈ traceLists n b := ih b (b :: T)
          (by simp only [List.length_cons] at hlen ⊢; omega) rfl hboth.2
        have hImage : x :: b :: T ∈ (traceLists n b).image (List.cons x) :=
          Finset.mem_image.mpr ⟨b :: T, hmem, rfl⟩
        change x :: b :: T ∈ (neighbors x).biUnion
          (fun y : Cell K => (traceLists n y).image (List.cons x))
        have hnb : b ∈ neighbors x := localAdj_mem_neighbors x b hboth.1
        rw [Finset.mem_biUnion]
        exact ⟨b, hnb, hImage⟩

theorem cell_dist_symm {K : ℕ} (x y : Cell K) : dist x y = dist y x := by
  unfold SFLean.Full.Routes.dist
  congr 1
  funext i
  cases K with
  | zero =>
    let a : ℤ := x.coord i
    let b : ℤ := y.coord i
    change Int.natAbs (a-b) = Int.natAbs (b-a)
    have heq : a-b = -(b-a) := by omega
    rw [heq, Int.natAbs_neg]
  | succ k => simp only [coordDist, Nat.dist_comm]

theorem component_refl {K : ℕ} {B : Set (Cell K)} {x : Cell K} (hx : x ∈ B) :
    x ∈ component 1 B x := ⟨hx, hx, .refl⟩

theorem component_step {K : ℕ} {B : Set (Cell K)} {x u v : Cell K}
    (hu : u ∈ component 1 B x) (hv : v ∈ B) (huv : rangeAdj 1 u v) :
    v ∈ component 1 B x := ⟨hu.1, hv, hu.2.2.tail ⟨hu.2.1, hv, huv⟩⟩

theorem component_trace {K : ℕ} (B : Set (Cell K)) (x : Cell K) (m : ℕ)
    (hx : x ∈ B) (hm : 1 ≤ m) (hsize : atLeast m (component 1 B x)) :
    ∃ W ∈ traceLists (2*(m-1)) x, W.toFinset.card = m ∧ (W.toFinset : Set (Cell K)) ⊆ B := by
  let R := fun a b : Cell K => a ∈ component 1 B x ∧ b ∈ component 1 B x ∧ rangeAdj 1 a b
  have hR : ∀ ⦃a b⦄, R a b → R b a := by
    rintro a b ⟨ha, hb, hab⟩
    refine ⟨hb, ha, hab.1.symm, ?_⟩
    rw [cell_dist_symm]; exact hab.2
  have hreach : ∀ y ∈ component 1 B x, Relation.ReflTransGen R x y := by
    intro y hy
    induction hy.2.2 with
    | refl => exact .refl
    | @tail u v hxu huv ih =>
      have hu : u ∈ component 1 B x := ⟨hx, huv.1, hxu⟩
      exact (ih hu).tail ⟨hu, component_step hu huv.2.1 huv.2.2, huv.2.2⟩
  obtain ⟨F, hF, hcard⟩ := hsize
  obtain ⟨W, hc, hh, hl, hs, ha⟩ := finite_trace hR (component 1 B x)
    (fun _ _ h => h.2.1) x (component_refl hx) hreach F hF m hm hcard
  refine ⟨W, mem_traceLists _ x W hl hh ?_, by
    convert hs using 1
    apply congrArg Finset.card
    ext a
    simp, ?_⟩
  · exact hc.imp fun _ _ h => dist_one_localAdj _ _ h.2.2.2
  · intro a haW
    exact (ha a (by simpa using haW)).2.1

end SFLean.Full.W.RTW082
