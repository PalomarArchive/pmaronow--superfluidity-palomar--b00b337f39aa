module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Set.Enumerate
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace SFLean.Full.W.ENW027

open Filter
open scoped Topology

variable {J : Type*}

theorem finite_superlevel {p : J → ℝ} (hp : Summable p) {r : ℝ} (hr : 0 < r) :
    Set.Finite {j | r ≤ p j} := by
  have h : ∀ᶠ j in cofinite, p j < r :=
    hp.tendsto_cofinite_zero.eventually (gt_mem_nhds hr)
  simpa only [eventually_cofinite, not_lt] using h

theorem exists_maximum {p : J → ℝ} (hp : Summable p) (hpos : ∀ j, 0 < p j)
    (s : Set J) (hs : s.Nonempty) : ∃ j ∈ s, ∀ k ∈ s, p k ≤ p j := by
  classical
  obtain ⟨j, hj⟩ := hs
  have hf := (finite_superlevel hp (hpos j)).inter_of_right s
  let t := hf.toFinset
  have ht : j ∈ t := by simp [t, hj]
  obtain ⟨k, hk, hmax⟩ := t.exists_max_image p ⟨j, ht⟩
  refine ⟨k, (hf.mem_toFinset.mp hk).1, ?_⟩
  intro l hl
  by_cases h : p j ≤ p l
  · exact hmax l (by simp [t, hl, h])
  · exact (le_of_lt (lt_of_not_ge h)).trans (hmax j ht)

theorem sorted_enumeration {p : J → ℝ} (hp : Summable p) (hpos : ∀ j, 0 < p j) :
    ∃ e : ℕ → Option J,
      (∀ j, ∃ n, e n = some j) ∧
      (∀ n m j, e n = some j → e m = some j → n = m) ∧
      Antitone (fun n => (e n).elim 0 p) := by
  classical
  let sel : Set J → Option J := fun s =>
    if h : s.Nonempty then some (Classical.choose (exists_maximum hp hpos s h)) else none
  have hmem : ∀ s j, sel s = some j → j ∈ s := by
    intro s j hj
    dsimp only [sel] at hj
    split_ifs at hj with h
    · cases Option.some.inj hj
      exact (Classical.choose_spec (exists_maximum hp hpos s h)).1
  have hmax : ∀ s j, sel s = some j → ∀ k ∈ s, p k ≤ p j := by
    intro s j hj
    dsimp only [sel] at hj
    split_ifs at hj with h
    · cases Option.some.inj hj
      exact (Classical.choose_spec (exists_maximum hp hpos s h)).2
  have hsome : ∀ s j, j ∈ s → ∃ k, sel s = some k := by
    intro s j hj
    simp only [sel, dite_eq_left (show s.Nonempty from ⟨j, hj⟩)]
    exact ⟨_, rfl⟩
  have hlarge : ∀ (n : ℕ) (s : Set J) (j : J), j ∈ s →
      (∀ m, Set.enumerate sel s m ≠ some j) →
      ∃ k, Set.enumerate sel s n = some k ∧ p j ≤ p k := by
    intro n
    induction n with
    | zero =>
      intro s j hj _
      obtain ⟨k, hk⟩ := hsome s j hj
      exact ⟨k, hk, hmax s k hk j hj⟩
    | succ n ih =>
      intro s j hj hn
      obtain ⟨k, hk⟩ := hsome s j hj
      have hne : j ≠ k := by
        intro h
        exact hn 0 (by simpa [Set.enumerate, h] using hk)
      have hj' : j ∈ s \ {k} := ⟨hj, by simpa using hne⟩
      have hn' : ∀ m, Set.enumerate sel (s \ {k}) m ≠ some j := by
        intro m hm
        exact hn (m + 1) (by simpa [Set.enumerate, hk] using hm)
      obtain ⟨l, hl, hle⟩ := ih (s \ {k}) j hj' hn'
      exact ⟨l, by simpa [Set.enumerate, hk] using hl, hle⟩
  have hsurj : ∀ j, ∃ n, Set.enumerate sel Set.univ n = some j := by
    intro j
    by_contra! hn
    choose f hf hle using fun n => hlarge n Set.univ j (Set.mem_univ _) hn
    have hinj : Function.Injective f := by
      intro n m h
      apply Set.enumerate_inj sel hmem (hf n)
      simpa only [h] using hf m
    have hrange : (Set.range f).Finite :=
      (finite_superlevel hp (hpos j)).subset (by rintro _ ⟨n, rfl⟩; exact hle n)
    exact Set.infinite_range_of_injective hinj hrange
  have hstep : ∀ n s, (Set.enumerate sel s (n + 1)).elim 0 p ≤
      (Set.enumerate sel s n).elim 0 p := by
    intro n
    induction n with
    | zero =>
      intro s
      cases hs : sel s with
      | none => simp [Set.enumerate, hs]
      | some j =>
        cases ht : sel (s \ {j}) with
        | none => simpa [Set.enumerate, hs, ht] using (hpos j).le
        | some k =>
          simpa [Set.enumerate, hs, ht] using hmax s j hs k (hmem _ _ ht).1
    | succ n ih =>
      intro s
      cases hs : sel s with
      | none => simp [Set.enumerate, hs]
      | some j => simpa [Set.enumerate, hs] using ih (s \ {j})
  exact ⟨Set.enumerate sel Set.univ, hsurj,
    fun _ _ _ => Set.enumerate_inj sel hmem,
    antitone_nat_of_succ_le (fun n => hstep n Set.univ)⟩

theorem hasSum_enumeration {G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    (e : ℕ → Option J) (hsurj : ∀ j, ∃ n, e n = some j)
    (hinj : ∀ n m j, e n = some j → e m = some j → n = m)
    {f : J → G} {z : G} (hf : HasSum f z) :
    HasSum (fun n => (e n).elim 0 f) z := by
  classical
  let g : J → ℕ := fun j => Nat.find (hsurj j)
  have hg (j : J) : e (g j) = some j := Nat.find_spec (hsurj j)
  have hgi : Function.Injective g := by
    intro i j h
    exact Option.some.inj ((hg i).symm.trans ((congrArg e h).trans (hg j)))
  apply (hgi.hasSum_iff ?_).mp
  · simpa only [Function.comp_def, hg, Option.elim_some] using hf
  · intro n hn
    cases he : e n with
    | none => simp
    | some j => exact (hn ⟨j, (hinj (g j) n j (hg j) he)⟩).elim

end SFLean.Full.W.ENW027
