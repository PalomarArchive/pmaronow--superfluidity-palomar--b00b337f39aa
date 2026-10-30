module

public import SFLean.W.RTW010.MetricBounds
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

@[expose] public section

/-! Connected finite sets are covered by closed walks of twice their size minus two. -/

noncomputable section
open scoped BigOperators Classical

namespace SFLean.Full.W.RTW010

open SFLean.Full.Routes

theorem insert_excursion {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {x u v : α} (w : G.Walk x x) (hu : u ∈ w.support) (h : G.Adj u v) :
    ∃ w' : G.Walk x x, w'.length = w.length+2 ∧
      w'.support.toFinset = insert v w.support.toFinset := by
  let a := w.takeUntil u hu
  let b := w.dropUntil u hu
  let e : G.Walk u u := .cons h (.cons h.symm .nil)
  let w' := (a.append e).append b
  have hab : a.append b = w := w.take_spec hu
  have hlen : a.length+b.length = w.length := by
    simpa using congrArg SimpleGraph.Walk.length hab
  refine ⟨w', ?_, ?_⟩
  · simp only [w', e, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil]
    omega
  · ext z
    have hm : z ∈ w.support ↔ z ∈ a.support ∨ z ∈ b.support := by
      rw [← hab, SimpleGraph.Walk.mem_support_append_iff]
    simp only [w', e, List.mem_toFinset, Finset.mem_insert,
      SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.mem_cons]
    have hau : u ∈ a.support := a.end_mem_support
    aesop

theorem covering_walk {K r : ℕ} {F : Finset (Cell K)}
    (hc : connected r (F : Set (Cell K))) {x : Cell K} (hx : x ∈ F) :
    ∃ w : (finiteRangeGraph r F).Walk x x,
      w.length = 2*(F.card-1) ∧ w.support.toFinset = F := by
  have hpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨x, hx⟩
  have grow : ∀ n, 1 ≤ n → n ≤ F.card →
      ∃ w : (finiteRangeGraph r F).Walk x x,
        w.length = 2*(n-1) ∧ w.support.toFinset.card = n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro h
      exact ⟨.nil, by simp, by simp⟩
    | @succ n hn ih =>
      intro hnF
      obtain ⟨w, hwlen, hwcard⟩ := ih (by omega)
      obtain ⟨y, hyF, hyw⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by omega : w.support.toFinset.card < F.card)
      obtain ⟨p⟩ := finiteRange_reachable hc hx hyF
      obtain ⟨d, hd, hdu, hdv⟩ := p.exists_boundary_dart (w.support.toFinset : Set (Cell K))
        (by simp) hyw
      obtain ⟨w', hw'len, hw'support⟩ := insert_excursion w (List.mem_toFinset.mp hdu) d.adj
      refine ⟨w', ?_, ?_⟩
      · rw [hw'len, hwlen]
        omega
      · rw [hw'support, Finset.card_insert_of_notMem hdv, hwcard]
  obtain ⟨w, hwlen, hwcard⟩ := grow F.card hpos le_rfl
  exact ⟨w, hwlen, Finset.eq_of_subset_of_card_le (walk_support_subset w hx) hwcard.ge⟩

def cellBall {K : ℕ} (r : ℕ) (x : Cell K) : Finset (Cell K) :=
  (offsets r).image fun d => (⟨fun i => x.coord i+(d i : ZMod K)⟩ : Cell K)

theorem cellBall_card {K : ℕ} (r : ℕ) (x : Cell K) : (cellBall r x).card ≤ (2*r+1)^3 :=
  Finset.card_image_le.trans (offsets_card r).le

theorem mem_cellBall {K r : ℕ} {x y : Cell K} (hxy : Routes.dist x y ≤ r) : y ∈ cellBall r x := by
  let d := fun i => (y.coord i-x.coord i).valMinAbs
  have hd : ∀ i, (d i).natAbs ≤ r := by
    intro i
    rw [← coordDist_eq_minAbs]
    exact (coordDist_le_distance y x i).trans (by rw [distance_symm]; exact hxy)
  refine Finset.mem_image.mpr ⟨d, ?_, ?_⟩
  · simp only [offsets, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hi : ((d i).natAbs : ℤ) ≤ r := by exact_mod_cast hd i
    rw [← Int.abs_eq_natAbs] at hi
    exact abs_le.mp hi
  · apply congrArg Cell.mk
    funext i
    simp [d]

def traceLists {K : ℕ} (r : ℕ) : ℕ → Cell K → Finset (List (Cell K))
  | 0, x => {[x]}
  | n+1, x => (cellBall r x).biUnion fun y => (traceLists r n y).image (List.cons x)

theorem traceLists_card {K : ℕ} (r n : ℕ) (x : Cell K) :
    (traceLists r n x).card ≤ ((2*r+1)^3)^n := by
  induction n generalizing x with
  | zero => simp [traceLists]
  | succ n ih =>
    calc
      _ ≤ ∑ y ∈ cellBall r x, ((traceLists r n y).image (List.cons x)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ y ∈ cellBall r x, ((2*r+1)^3)^n := by
        apply Finset.sum_le_sum
        intro y hy
        exact Finset.card_image_le.trans (ih y)
      _ = (cellBall r x).card * ((2*r+1)^3)^n := by simp
      _ ≤ (2*r+1)^3 * ((2*r+1)^3)^n := Nat.mul_le_mul_right _ (cellBall_card r x)
      _ = _ := (pow_succ' ((2*r+1)^3) n).symm

theorem walk_support_mem_traceLists {K r : ℕ} {F : Finset (Cell K)} {x y : Cell K}
    (w : (finiteRangeGraph r F).Walk x y) : w.support ∈ traceLists r w.length x := by
  induction w with
  | nil => simp [traceLists]
  | @cons a b z hab w ih =>
    exact Finset.mem_biUnion.mpr ⟨b, mem_cellBall hab.2.2.2,
      Finset.mem_image.mpr ⟨w.support, ih, rfl⟩⟩

theorem animalCount : AnimalCountStatement := by
  intro K r m x hK hr hm
  let T := (traceLists r (2*(m-1)) x).image List.toFinset
  have hsub : animalFamily r m x ⊆ (T : Set (Finset (Cell K))) := by
    intro F hF
    obtain ⟨hcard, hx, hc⟩ := hF
    obtain ⟨w, hwlen, hwsupport⟩ := covering_walk hc hx
    apply Finset.mem_image.mpr
    refine ⟨w.support, ?_, hwsupport⟩
    rw [← hcard, ← hwlen]
    exact walk_support_mem_traceLists w
  refine ⟨T.finite_toSet.subset hsub, ?_⟩
  calc
    (animalFamily r m x).ncard ≤ (T : Set (Finset (Cell K))).ncard :=
      Set.ncard_le_ncard hsub T.finite_toSet
    _ = T.card := by simp
    _ ≤ (traceLists r (2*(m-1)) x).card := Finset.card_image_le
    _ ≤ ((2*r+1)^3)^(2*(m-1)) := traceLists_card r _ x
    _ = (2*r+1)^(6*(m-1)) := by rw [← pow_mul]; congr 1; omega

end SFLean.Full.W.RTW010
