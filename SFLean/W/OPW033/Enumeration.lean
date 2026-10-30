module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Logic.Equiv.Set
public import SFLean.Full.Operators.Heat

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace SFLean.Full.W.OPW033

/-- Ordering by value, with an injective natural-number code breaking ties. -/
def precedes {α : Type*} (f : α → ℝ) (code : α → ℕ) (a b : α) : Prop :=
  f a < f b ∨ f a = f b ∧ code a < code b

theorem precedes_trans {α : Type*} {f : α → ℝ} {code : α → ℕ}
    {a b c : α} (hab : precedes f code a b) (hbc : precedes f code b c) :
    precedes f code a c := by
  rcases hab with hab | ⟨hab, hcodeab⟩
  · exact Or.inl (hab.trans_le (hbc.elim le_of_lt (fun h => h.1.le)))
  · rcases hbc with hbc | ⟨hbc, hcodebc⟩
    · exact Or.inl (hab.trans_lt hbc)
    · exact Or.inr ⟨hab.trans hbc, hcodeab.trans hcodebc⟩

theorem not_precedes_self {α : Type*} (f : α → ℝ) (code : α → ℕ) (a : α) :
    ¬ precedes f code a a := by
  simp [precedes]

/-- Finite sublevels allow a bijective enumeration that preserves value order. -/
theorem exists_monotone_equiv_of_finite_sublevels {α : Type*} [Infinite α] [Countable α]
    (f : α → ℝ) (hfinite : ∀ b, {a | f a ≤ f b}.Finite) :
    ∃ e : ℕ ≃ α, Monotone (fun n => f (e n)) := by
  classical
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat α
  let lower (b : α) : Set α := {a | precedes f code a b}
  have hfinite_lower (b : α) : (lower b).Finite :=
    (hfinite b).subset (fun _ h => h.elim le_of_lt (fun h => h.1.le))
  let rank (a : α) : ℕ := (lower a).ncard
  have hrank_lt {a b : α} (hab : precedes f code a b) : rank a < rank b := by
    apply Set.ncard_lt_ncard ?_ (hfinite_lower b)
    refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro c hc
      exact precedes_trans hc hab
    · intro heq
      have haa : a ∈ lower a := heq.symm ▸ hab
      exact not_precedes_self f code a haa
  have hrank_inj : Function.Injective rank := by
    intro a b heq
    rcases lt_trichotomy (f a) (f b) with hab | hab | hba
    · have := hrank_lt (Or.inl hab)
      omega
    · rcases lt_trichotomy (code a) (code b) with hlt | heqcode | hgt
      · have := hrank_lt (Or.inr ⟨hab, hlt⟩)
        omega
      · exact hcode heqcode
      · have := hrank_lt (Or.inr ⟨hab.symm, hgt⟩)
        omega
    · have := hrank_lt (Or.inl hba)
      omega
  have hrank_le {a b : α} (hab : rank a ≤ rank b) : f a ≤ f b := by
    by_contra h
    have := hrank_lt (Or.inl (lt_of_not_ge h))
    omega
  let er : α ≃ Set.range rank := Equiv.ofInjective rank hrank_inj
  have : Infinite (Set.range rank) := Infinite.of_injective er er.injective
  let en : ℕ ≃o Set.range rank := Nat.Subtype.orderIsoOfNat (Set.range rank)
  refine ⟨en.toEquiv.trans er.symm, ?_⟩
  intro m n hmn
  apply hrank_le
  change rank (er.symm (en m)) ≤ rank (er.symm (en n))
  have hval : (en m).val ≤ (en n).val := en.monotone hmn
  simpa only [er, Equiv.apply_ofInjective_symm] using hval

/-- Positive quadratic lattice energies have finite sublevels in finite dimension. -/
theorem finite_lattice_quadratic_sublevel {ι : Type*} [Fintype ι]
    (c E : ℝ) (hc : 0 < c) :
    {k : ι → ℤ | c * ∑ p, (k p : ℝ) ^ 2 ≤ E}.Finite := by
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.sqrt (E / c))
  apply (Set.Finite.pi (fun _ : ι => Set.finite_Icc (-(M : ℤ)) M)).subset
  intro k hk p _
  have hp : (k p : ℝ) ^ 2 ≤ ∑ q, (k q : ℝ) ^ 2 :=
    Finset.single_le_sum (fun q _ => sq_nonneg (k q : ℝ)) (Finset.mem_univ p)
  have hx : (k p : ℝ) ^ 2 ≤ E / c := by
    apply (le_div_iff₀ hc).mpr
    calc
      (k p : ℝ) ^ 2 * c = c * (k p : ℝ) ^ 2 := mul_comm _ _
      _ ≤ c * ∑ q, (k q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hp hc.le
      _ ≤ E := hk
  have hC : 0 ≤ E / c := (sq_nonneg (k p : ℝ)).trans hx
  have ha : |(k p : ℝ)| ≤ Real.sqrt (E / c) := by
    nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg (E / c),
      sq_abs (k p : ℝ), abs_nonneg (k p : ℝ)]
  have hh := abs_le.mp (ha.trans hM.le)
  constructor
  · exact_mod_cast hh.1
  · exact_mod_cast hh.2

theorem FreeTorusEnumerationStatement_holds :
    SFLean.Full.Operators.FreeTorusEnumerationStatement := by
  intro N hN L
  have : Nonempty (SFLean.Full.Operators.Direction N) := ⟨(⟨0, hN⟩, 0)⟩
  apply exists_monotone_equiv_of_finite_sublevels
  intro b
  apply finite_lattice_quadratic_sublevel
  exact sq_pos_of_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) L.property)

end SFLean.Full.W.OPW033
