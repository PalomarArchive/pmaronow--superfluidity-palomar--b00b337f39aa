module

public import SFLean.W.RTW036.BallCode
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RTW036

open SFLean.Full.Routes

def rangeGraph {K : ℕ} (r : ℕ) : SimpleGraph (Cell K) where
  Adj := rangeAdj r
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, (cell_dist_symm y x).trans_le h.2⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

theorem boundary_edge {K : ℕ} {r : ℕ} {F S : Finset (Cell K)} {x y : Cell K}
    (hx : x ∈ S) (hy : y ∉ S) (h : reaches r (F : Set (Cell K)) x y) :
    ∃ a ∈ S, ∃ b ∈ F, b ∉ S ∧ rangeAdj r a b := by
  rcases h with ⟨_, _, h⟩
  induction h with
  | refl => exact (hy hx).elim
  | @tail y z hpath hedge ih =>
    by_cases hys : y ∈ S
    · exact ⟨y, hys, z, hedge.2.1, hy, hedge.2.2⟩
    · exact ih hys hedge.1

theorem exists_closed_cover {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (F : Finset V) (x : V) (hx : x ∈ F)
    (hb : ∀ S : Finset V, x ∈ S → S ⊆ F → S.card < F.card →
      ∃ a ∈ S, ∃ b ∈ F, b ∉ S ∧ G.Adj a b) :
    ∃ w : G.Walk x x, w.length = 2*(F.card-1) ∧ w.support.toFinset = F := by
  classical
  have hg (k : ℕ) (hk : k < F.card) :
      ∃ S : Finset V, S ⊆ F ∧ S.card = k+1 ∧
        ∃ w : G.Walk x x, w.length = 2*k ∧ w.support.toFinset = S := by
    induction k with
    | zero =>
      refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp, .nil, ?_, ?_⟩
      · rfl
      · simp
    | succ k ih =>
      obtain ⟨S, hSF, hcard, w, hwlen, hws⟩ := ih (by omega)
      have hxS : x ∈ S := by
        rw [← hws, List.mem_toFinset]
        exact w.start_mem_support
      obtain ⟨a, ha, b, hbF, hbS, hab⟩ := hb S hxS hSF (by omega)
      have haW : a ∈ w.support := by simpa [← hws] using ha
      let p := w.takeUntil a haW
      let q := w.dropUntil a haW
      let w' : G.Walk x x := p.append (.cons hab (.cons hab.symm q))
      have hpq : p.append q = w := w.take_spec haW
      have hlen : p.length + q.length = w.length := by
        rw [← SimpleGraph.Walk.length_append, hpq]
      refine ⟨insert b S, Finset.insert_subset hbF hSF, ?_, w', ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hbS, hcard]
      · simp only [w', SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
        omega
      · ext z
        simp only [List.mem_toFinset, Finset.mem_insert]
        have hmem := SimpleGraph.Walk.mem_support_append_iff p q (t := z)
        rw [hpq] at hmem
        simp only [w', SimpleGraph.Walk.mem_support_append_iff,
          SimpleGraph.Walk.support_cons, List.mem_cons]
        have haP : a ∈ p.support := p.end_mem_support
        have hza : z = a → z ∈ p.support := by
          rintro rfl
          exact haP
        have hzS : z ∈ S ↔ z ∈ w.support := by rw [← hws, List.mem_toFinset]
        tauto
  obtain ⟨S, hSF, hcard, w, hwlen, hws⟩ := hg (F.card-1) (by
    have := Finset.card_pos.mpr ⟨x, hx⟩
    omega)
  have hS : S = F := Finset.eq_of_subset_of_card_le hSF (by omega)
  exact ⟨w, hwlen, hws.trans hS⟩

theorem animal_closed_cover {K r m : ℕ} {x : Cell K} {F : Finset (Cell K)}
    (hF : F ∈ animalFamily r m x) :
    ∃ w : (rangeGraph r).Walk x x,
      w.length = 2*(m-1) ∧ w.support.toFinset = F := by
  rcases hF with ⟨hcard, hx, hconn⟩
  rw [← hcard]
  apply exists_closed_cover (rangeGraph r) F x hx
  intro S hxS hSF hlt
  obtain ⟨y, hyF, hyS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact boundary_edge hxS hyS (hconn.2 x hx y hyF)

end SFLean.Full.W.RTW036
