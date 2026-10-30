module

public import SFLean.Full.Torus.InsertionNodes
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX034

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem exists_pair_permutation {α : Type*} [DecidableEq α]
    (a b c d : α) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ e : Equiv.Perm α, e a = c ∧ e b = d := by
  let f : Bool → α := fun x => if x then a else b
  let g : Bool → α := fun x => if x then c else d
  have hf : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp_all [f]
  have hg : Function.Injective g := by
    intro x y h
    cases x <;> cases y <;> simp_all [g]
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨e, by simpa [f, g] using he true, by simpa [f, g] using he false⟩

theorem cell_cover (p : SlabParams) (x : Torus (side p)) :
    ∃ v : Cell p, inCell p v x := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  have hc (c : Fin 3) : ∃ v : Fin p.K.val, ∃ u ∈ Ico (-(1/2 : ℝ)) (1/2),
      x c = ((v.val : ℝ) + u : ℝ) := by
    let z := AddCircle.equivIco (side p).val (-(1/2 : ℝ)) (x c)
    have h0 : 0 ≤ z.val + 1/2 := by linarith [z.property.1]
    have hK : z.val + 1/2 < (p.K.val : ℝ) := by
      have hz := z.property.2
      change z.val < -(1/2 : ℝ) + (p.K.val : ℝ) at hz
      linarith
    let n : ℕ := ⌊z.val + 1/2⌋₊
    have hn : n < p.K.val := (Nat.floor_lt h0).mpr hK
    refine ⟨⟨n, hn⟩, z.val - n, ⟨?_, ?_⟩, ?_⟩
    · have hh := Nat.floor_le h0
      change (n : ℝ) ≤ z.val + 1/2 at hh
      linarith
    · have hh := Nat.lt_floor_add_one (z.val + 1/2)
      change z.val + 1/2 < (n : ℝ) + 1 at hh
      linarith
    · convert (show (z.val : AddCircle (side p).val) = x c from
        AddCircle.coe_equivIco).symm using 1 <;> congr 1 <;> ring
  choose v u hu hx using hc
  exact ⟨v, fun c => ⟨u c, hu c, hx c⟩⟩

def regroup (p : SlabParams) (n : ℕ) : SlabParams := {p with m := 1, M := n}

theorem standing_regroup (p : SlabParams) (hp : standing p) (n : ℕ) (hn : 1 ≤ n) :
    standing (regroup p n) := by
  rcases hp with ⟨hsc, hN, hK, hD, ha, ht, hβ, hscale, _, _⟩
  exact ⟨hsc, hN, hK, hD, ha, ht, hβ, hscale, le_rfl, hn⟩

theorem radius_lt_one (p : SlabParams) (hp : standing p) : r p < 1 := by
  have hscale := hp.2.2.2.2.2.2.2.1
  rcases hscale with ⟨_, _, _, _, _, hr, hs⟩
  linarith

def displacedPath (p : SlabParams) (η : RowPath p) : RowPath p :=
  ⟨fun s c => η s c + ((if c = 0 then (1 : ℝ) else 0) : AddCircle (side p).val),
    by fun_prop⟩

theorem displacedPath_distance (p : SlabParams) (hp : standing p)
    (η : RowPath p) (s : Time) :
    torusDistance (side p) (η s) (displacedPath p η s) = 1 := by
  have hK : 2 ≤ (side p).val := by
    have hh : 2000 ≤ p.K.val := hp.2.2.1
    change (2 : ℝ) ≤ (p.K.val : ℝ)
    exact_mod_cast (by omega : 2 ≤ p.K.val)
  have hnorm : ‖((1 : ℝ) : AddCircle (side p).val)‖ = 1 := by
    simpa using (AddCircle.norm_coe_eq_abs_iff (side p).val (x := 1) (ne_of_gt (side p).property)).mpr
      (by rw [abs_of_pos (side p).property]; norm_num; linarith)
  simp [torusDistance, displacedPath, Fin.sum_univ_three,
    dist_eq_norm, sub_add_eq_sub_sub, hnorm]

end SFLean.Full.W.LTX034
