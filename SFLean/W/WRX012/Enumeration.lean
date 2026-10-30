module

public import SFLean.Full.Response.MomentumNodes
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

noncomputable section
set_option autoImplicit false

open Set

namespace SFLean.Full.W.WRX012

/-- A monotone list with finite fibers splits into strictly ordered finite blocks. -/
theorem finite_fiber_enumeration (e : ℕ → ℝ) (he : Monotone e)
    (hf : ∀ x, {i | e i = x}.Finite) :
    ∃ E : ℕ → ℝ, StrictMono E ∧ ∃ d : ℕ → ℕ, (∀ k, 0 < d k) ∧
      ∃ q : (k : ℕ) → Fin (d k) → ℕ,
        Function.Bijective (fun i : Σ k, Fin (d k) => q i.1 i.2) ∧
        ∀ k j, e (q k j) = E k := by
  classical
  let S : Set ℕ := {n | ∀ i, e i = e n → n ≤ i}
  have hfirst (n : ℕ) : ∃ m ∈ S, e m = e n := by
    let h : ∃ m, e m = e n := ⟨n, rfl⟩
    refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
    intro i hi
    exact Nat.find_min' h (hi.trans (Nat.find_spec h))
  have hrange : Set.range e = e '' S := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      obtain ⟨m, hm, heq⟩ := hfirst n
      exact ⟨m, hm, heq⟩
    · rintro ⟨m, _, rfl⟩
      exact ⟨m, rfl⟩
  have hS : S.Infinite := by
    intro hfin
    have hr : (Set.range e).Finite := hrange.symm ▸ hfin.image e
    have hu := hr.preimage' (fun x _ => hf x)
    exact Set.infinite_univ (by simpa using hu)
  letI : Infinite S := hS.to_subtype
  let p : ℕ ≃o S := Nat.Subtype.orderIsoOfNat S
  let E : ℕ → ℝ := fun k => e (p k)
  have hE : StrictMono E := by
    intro k l hkl
    have hlt : (p k : ℕ) < p l := p.strictMono hkl
    refine lt_of_le_of_ne (he hlt.le) ?_
    intro hh
    exact (not_le_of_gt hlt) ((p l).property _ hh)
  let F (k : ℕ) := {i : ℕ // e i = E k}
  have hF (k : ℕ) : Finite (F k) := (hf (E k)).to_subtype
  letI (k : ℕ) : Fintype (F k) := Fintype.ofFinite (F k)
  let d (k : ℕ) := Fintype.card (F k)
  let r (k : ℕ) : Fin (d k) ≃ F k := (Fintype.equivFin (F k)).symm
  let q (k : ℕ) (j : Fin (d k)) : ℕ := r k j
  have hd (k : ℕ) : 0 < d k := by
    have : Nonempty (F k) := ⟨⟨p k, rfl⟩⟩
    exact Fintype.card_pos
  refine ⟨E, hE, d, hd, q, ⟨?_, ?_⟩, fun k j => (r k j).property⟩
  · rintro ⟨k, i⟩ ⟨l, j⟩ hij
    have hkl : k = l := hE.injective (by
      change E k = E l
      rw [← (r k i).property, ← (r l j).property]
      exact congrArg e hij)
    subst l
    have hsub : r k i = r k j := Subtype.ext hij
    exact congrArg (Sigma.mk k) ((r k).injective hsub)
  · intro n
    obtain ⟨m, hm, hmn⟩ := hfirst n
    obtain ⟨k, hk⟩ := p.surjective ⟨m, hm⟩
    have hn : e n = E k := by
      change e n = e (p k)
      rw [hk]
      exact hmn.symm
    obtain ⟨j, hj⟩ := (r k).surjective ⟨n, hn⟩
    exact ⟨⟨k, j⟩, congrArg Subtype.val hj⟩

end SFLean.Full.W.WRX012
