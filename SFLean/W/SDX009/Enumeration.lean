module

public import Mathlib.Data.Set.Enumerate
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.SDX009

variable {A : Type*}

theorem exists_weight_max (w : A → ℝ) (hw : ∀ i, 0 < w i)
    (hfinite : ∀ r : ℝ, 0 < r → {i | r ≤ w i}.Finite)
    (s : Set A) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, w j ≤ w i := by
  classical
  obtain ⟨a, ha⟩ := hs
  have ht : (s ∩ {i | w a ≤ w i}).Finite := (hfinite (w a) (hw a)).inter_of_right s
  obtain ⟨b, hb, hmax⟩ := ht.toFinset.exists_max_image w
    ⟨a, ht.mem_toFinset.mpr ⟨ha, le_refl (w a)⟩⟩
  simp only [Set.Finite.mem_toFinset] at hb hmax
  refine ⟨b, hb.1, fun j hj => ?_⟩
  by_cases h : w a ≤ w j
  · exact hmax j ⟨hj, h⟩
  · exact (le_of_not_ge h).trans hb.2

def maxSelector (w : A → ℝ) (hw : ∀ i, 0 < w i)
    (hfinite : ∀ r : ℝ, 0 < r → {i | r ≤ w i}.Finite) (s : Set A) : Option A := by
  classical
  exact if hs : s.Nonempty then some (exists_weight_max w hw hfinite s hs).choose else none

theorem maxSelector_spec (w : A → ℝ) (hw : ∀ i, 0 < w i)
    (hfinite : ∀ r : ℝ, 0 < r → {i | r ≤ w i}.Finite)
    (s : Set A) (a : A) (ha : maxSelector w hw hfinite s = some a) :
    a ∈ s ∧ ∀ j ∈ s, w j ≤ w a := by
  classical
  by_cases hs : s.Nonempty
  · simp only [maxSelector, dite_eq_left hs, Option.some.injEq] at ha
    subst a
    exact (exists_weight_max w hw hfinite s hs).choose_spec
  · simp [maxSelector, hs] at ha

theorem maxSelector_some (w : A → ℝ) (hw : ∀ i, 0 < w i)
    (hfinite : ∀ r : ℝ, 0 < r → {i | r ≤ w i}.Finite)
    (s : Set A) (hs : s.Nonempty) : ∃ a, maxSelector w hw hfinite s = some a := by
  simp only [maxSelector, dite_eq_left hs]
  exact ⟨_, rfl⟩

section Enumeration

variable (sel : Set A → Option A) (w : A → ℝ)
    (hmem : ∀ s a, sel s = some a → a ∈ s)
    (hmax : ∀ s a, sel s = some a → ∀ j ∈ s, w j ≤ w a)

include hmem hmax in
theorem enumerate_weight_antitone (hw : ∀ a, 0 ≤ w a) (s : Set A) :
    Antitone (fun n => (Set.enumerate sel s n).elim 0 w) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing s with
  | zero =>
    cases hb : sel s with
    | none => simp [Set.enumerate, hb]
    | some b =>
      cases ha : Set.enumerate sel (s \ {b}) 0 with
      | none =>
        change sel (s \ {b}) = none at ha
        simpa [Set.enumerate, hb, ha] using hw b
      | some a =>
        change sel (s \ {b}) = some a at ha
        have hamem := hmem (s \ {b}) a ha
        simpa [Set.enumerate, hb, ha] using hmax s b hb a hamem.1
  | succ n ih =>
    cases hb : sel s with
    | none => simp [Set.enumerate_eq_none_of_sel sel hb]
    | some b => simpa [Set.enumerate, hb] using ih (s \ {b})

include hmax in
theorem enumerate_missing_ge
    (hsome : ∀ s : Set A, s.Nonempty → ∃ a, sel s = some a)
    (n : ℕ) (s : Set A) (i : A) (hi : i ∈ s)
    (hmissing : ∀ k, Set.enumerate sel s k ≠ some i) :
    ∃ a, Set.enumerate sel s n = some a ∧ w i ≤ w a := by
  classical
  induction n generalizing s with
  | zero =>
    obtain ⟨a, ha⟩ := hsome s ⟨i, hi⟩
    exact ⟨a, ha, hmax s a ha i hi⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := hsome s ⟨i, hi⟩
    have hia : i ≠ a := by
      intro h
      apply hmissing 0
      simpa [Set.enumerate, h] using ha
    have hit : i ∈ s \ {a} := ⟨hi, by simpa using hia⟩
    have hmiss : ∀ k, Set.enumerate sel (s \ {a}) k ≠ some i := by
      intro k hk
      apply hmissing (k + 1)
      simpa [Set.enumerate, ha] using hk
    obtain ⟨b, hb, hle⟩ := ih (s \ {a}) hit hmiss
    exact ⟨b, by simpa [Set.enumerate, ha] using hb, hle⟩

include hmem hmax in
theorem enumerate_covers
    (hsome : ∀ s : Set A, s.Nonempty → ∃ a, sel s = some a)
    (hfinite : ∀ r : ℝ, 0 < r → {i | r ≤ w i}.Finite)
    (s : Set A) (i : A) (hi : i ∈ s) (hwi : 0 < w i) :
    ∃ n, Set.enumerate sel s n = some i := by
  classical
  by_contra h
  have hmissing : ∀ n, Set.enumerate sel s n ≠ some i := by simpa using h
  have he := fun n => enumerate_missing_ge sel w hmax hsome n s i hi hmissing
  let a : ℕ → A := fun n => (he n).choose
  have ha (n : ℕ) : Set.enumerate sel s n = some (a n) ∧ w i ≤ w (a n) :=
    (he n).choose_spec
  have hinj : Function.Injective a := by
    intro n m hnm
    exact Set.enumerate_inj sel hmem (ha n).1 (by rw [hnm]; exact (ha m).1)
  exact (hfinite (w i) hwi).not_infinite
    (Set.infinite_of_injective_forall_mem hinj (fun n => (ha n).2))

include hmem in
theorem hasSum_option_enumerate {B : Type*} [AddCommMonoid B] [TopologicalSpace B]
    (s : Set A) (hcover : ∀ a, ∃ n, Set.enumerate sel s n = some a)
    (f : A → B) (z : B) (hf : HasSum f z) :
    HasSum (fun n => (Set.enumerate sel s n).elim 0 f) z := by
  classical
  let j : A → ℕ := fun a => (hcover a).choose
  have hj (a : A) : Set.enumerate sel s (j a) = some a := (hcover a).choose_spec
  have hinj : Function.Injective j := by
    intro a b hab
    apply Option.some.inj
    rw [← hj a, ← hj b, hab]
  have hzero : ∀ n ∉ Set.range j, (Set.enumerate sel s n).elim 0 f = 0 := by
    intro n hn
    cases he : Set.enumerate sel s n with
    | none => rfl
    | some a =>
      exact (hn ⟨a, (Set.enumerate_inj sel hmem he (hj a)).symm⟩).elim
  apply (hinj.hasSum_iff hzero).mp
  exact hf.congr_fun (fun a => by simp [hj a])

end Enumeration

end SFLean.Full.W.SDX009
