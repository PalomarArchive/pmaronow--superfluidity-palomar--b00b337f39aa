module

public import SFLean.W.SLW008.Pasting

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace SFLean.Full.W.SLW008

open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem prefixPermutation_succ {N J : ℕ} {X : Type} [TopologicalSpace X]
    (p : Fin J → Slab N X) (j : Fin J) :
    prefixPermutation p (j.val + 1) = codeEquiv (p j).1 * prefixPermutation p j.val := by
  simp [prefixPermutation, List.range_succ, List.foldl_append, j.isLt]

theorem globalTime_physical (β δ : Duration)
    (htotal : (∑ j : Fin (slabCount β δ), (slabDuration β δ j).val) = β.val)
    (j : Fin (slabCount β δ)) (u : Time) :
    β.val * (globalTime β δ j u).val =
      prefixDuration β δ j + (slabDuration β δ j).val * u.val := by
  let s := fun k : Fin (slabCount β δ) => (slabDuration β δ k).val
  have hs (k) : 0 ≤ s k := (slabDuration β δ k).property.le
  have ha : 0 ≤ cutTime s j.val := by
    have h := cutTime_mono s hs (Nat.zero_le j.val)
    simpa only [cutTime_zero] using h
  have hb : cutTime s j.val + s j ≤ β.val := by
    have h := cutTime_mono s hs (Nat.succ_le_of_lt j.isLt)
    simpa only [cutTime_succ, cutTime_total, s, htotal] using h
  have h0 : 0 ≤ (cutTime s j.val + s j * u.val) / β.val :=
    div_nonneg (add_nonneg ha (mul_nonneg (hs j) u.property.1)) β.property.le
  have h1 : (cutTime s j.val + s j * u.val) / β.val ≤ 1 := by
    apply (div_le_one β.property).2
    have hmul := mul_le_mul_of_nonneg_left u.property.2 (hs j)
    linarith
  change β.val * max 0 (min 1 ((cutTime s j.val + s j * u.val) / β.val)) =
    cutTime s j.val + s j * u.val
  rw [min_eq_right h1, max_eq_right h0]
  field_simp [β.property.ne']

theorem compatible_joins_exists {N : ℕ} {X : Type} [TopologicalSpace X]
    (β δ : Duration) (hJ : 0 < slabCount β δ)
    (htotal : (∑ j : Fin (slabCount β δ), (slabDuration β δ j).val) = β.val)
    (w : Decomposed N X β δ) (hw : Compatible β δ w) :
    ∃ x : SlabPath N X, Joins β δ w.2 x := by
  let s := fun j : Fin (slabCount β δ) => (slabDuration β δ j).val
  let q : Fin (slabCount β δ) → C(Time, Config N X) := fun j =>
    ⟨fun u i => (w.2 j).2 u (prefixPermutation w.2 j.val i), by fun_prop⟩
  let b : ℕ → Config N X := fun n i =>
    w.1 ⟨n % slabCount β δ, Nat.mod_lt _ hJ⟩ (prefixPermutation w.2 n i)
  have hstart (j : Fin (slabCount β δ)) : q j zeroTime = b j.val := by
    funext i
    change (w.2 j).2 zeroTime (prefixPermutation w.2 j.val i) = _
    rw [(hw j).1]
    simp [b, Nat.mod_eq_of_lt j.isLt]
  have hend (j : Fin (slabCount β δ)) : q j oneTime = b (j.val + 1) := by
    funext i
    change (w.2 j).2 oneTime (prefixPermutation w.2 j.val i) = _
    rw [(hw j).2]
    simp [b, prefixPermutation_succ, nextIndex, codeEquiv]
  obtain ⟨f, hf⟩ := finite_pasting s (fun j => (slabDuration β δ j).property) q b hstart hend
  let x : SlabPath N X := ⟨fun t => f (β.val * t.val), by fun_prop⟩
  refine ⟨x, ?_⟩
  intro j u i
  change f (β.val * (globalTime β δ j u).val) i = _
  rw [globalTime_physical β δ htotal]
  exact congrFun (hf j u) i

theorem CatGluingStatement_holds : SFLean.Full.Slabs.CatGluingStatement := by
  intro N X _ _ _ G β δ hle hs w hw
  obtain ⟨hn, _, _, htotal, _, _⟩ := hs β δ hle
  have hJ : 0 < slabCount β δ := by
    unfold slabCount
    omega
  have hexists := compatible_joins_exists β δ hJ htotal w hw
  rw [catPath, dite_eq_left hexists]
  exact hexists.choose_spec

end SFLean.Full.W.SLW008
