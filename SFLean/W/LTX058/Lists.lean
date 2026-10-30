module

public import SFLean.Full.Torus.Vocabulary
public import OAI.Analysis.HardSphere.Conditioning.Sampling
public import Mathlib.Data.Finset.Powerset

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX058

def prefixChoices {α : Type*} [DecidableEq α] (E : Finset α) (k : ℕ) :
    Finset (List α) :=
  (E.toList.permutations.map (List.take k)).toFinset

theorem mem_prefixChoices {α : Type*} [DecidableEq α] (E : Finset α) (k : ℕ)
    (hk : k ≤ E.card) (l : List α) :
    l ∈ prefixChoices E k ↔ l.Nodup ∧ l.toFinset ⊆ E ∧ l.length = k := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have hp := List.mem_permutations.mp hq
    refine ⟨(hp.nodup_iff.mpr E.nodup_toList).take, ?_, ?_⟩
    · intro x hx
      exact E.mem_toList.mp (hp.mem_iff.mp (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
    · simp only [List.length_take, hp.length_eq, Finset.length_toList, min_eq_left hk]
  · rintro ⟨hn, hs, hl⟩
    let q := l ++ (E \ l.toFinset).toList
    have hqn : q.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hn, (E \ l.toFinset).nodup_toList, ?_⟩
      intro x hx y hy hxy
      subst y
      have hh := Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)
      exact hh.2 (List.mem_toFinset.mpr hx)
    have hqe : q.toFinset = E := by
      ext x
      simp only [q, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
        Finset.mem_toList, Finset.mem_sdiff]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact hs (List.mem_toFinset.mpr h)
        · exact h
      · intro h
        by_cases hx : x ∈ l
        · exact Or.inl hx
        · exact Or.inr ⟨h, hx⟩
    have hqp : q.Perm E.toList :=
      List.perm_of_nodup_nodup_toFinset_eq hqn E.nodup_toList (by simpa using hqe)
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨q, List.mem_permutations.mpr hqp, ?_⟩
    simp [q, ← hl]

theorem exists_perm_preserving {α : Type*} [DecidableEq α] (E U V : Finset α)
    (hU : U ⊆ E) (hV : V ⊆ E) (hc : U.card = V.card) :
    ∃ σ : Equiv.Perm α, (∀ x, x ∈ E ↔ σ x ∈ E) ∧ U.image σ = V := by
  let e : U ≃ V := U.equivOfCardEq hc
  let g : U → E := fun x => ⟨x.val, hU x.property⟩
  let h : U → E := fun x => ⟨(e x).val, hV (e x).property⟩
  have hg : Function.Injective g := by
    intro x y hh
    apply Subtype.ext
    exact congrArg (fun z : E => z.val) hh
  have hh : Function.Injective h := by
    intro x y hh
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun z : E => z.val) hh
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair g h hg hh
  let σ : Equiv.Perm α := Equiv.Perm.ofSubtype τ
  have hσ (x : α) (hx : x ∈ E) : σ x = (τ ⟨x, hx⟩).val :=
    Equiv.Perm.ofSubtype_apply_of_mem τ hx
  refine ⟨σ, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      rw [hσ x hx]
      exact (τ ⟨x, hx⟩).property
    · intro hx
      by_contra hnx
      have hn : σ x = x := Equiv.Perm.ofSubtype_apply_of_not_mem τ hnx
      exact hnx (hn ▸ hx)
  · ext y
    constructor
    · rintro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [hσ x (hU hx)]
      have he := congrArg Subtype.val (hτ ⟨x, hx⟩)
      change (τ ⟨x, hU hx⟩).val = (e ⟨x, hx⟩).val at he
      rw [he]
      exact (e ⟨x, hx⟩).property
    · intro hy
      let x := e.symm ⟨y, hy⟩
      apply Finset.mem_image.mpr
      refine ⟨x.val, x.property, ?_⟩
      rw [hσ x.val (hU x.property)]
      have he := congrArg Subtype.val (hτ x)
      change (τ ⟨x.val, hU x.property⟩).val = (e x).val at he
      rw [he]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)

theorem map_mem_prefixChoices {α : Type*} [DecidableEq α] (E : Finset α) (k : ℕ)
    (hk : k ≤ E.card) (σ : Equiv.Perm α) (hσ : ∀ x, x ∈ E → σ x ∈ E)
    (l : List α) (hl : l ∈ prefixChoices E k) : l.map σ ∈ prefixChoices E k := by
  obtain ⟨hn, hs, hlen⟩ := (mem_prefixChoices E k hk l).mp hl
  apply (mem_prefixChoices E k hk _).mpr
  refine ⟨hn.map σ.injective, ?_, by simpa using hlen⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact hσ y (hs (List.mem_toFinset.mpr hy))

def block {α : Type*} [DecidableEq α] (d M : ℕ) (l : List α) : Finset α :=
  ((l.drop d).take M).toFinset

theorem block_map {α : Type*} [DecidableEq α] (d M : ℕ) (l : List α)
    (σ : Equiv.Perm α) : block d M (l.map σ) = (block d M l).image σ := by
  unfold block
  rw [← List.map_drop, ← List.map_take]
  ext x
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]

theorem block_fiber_card_eq {α : Type*} [DecidableEq α] (E : Finset α) (k : ℕ)
    (hk : k ≤ E.card) (d M : ℕ) (U V : Finset α) (hU : U ⊆ E) (hV : V ⊆ E)
    (hc : U.card = V.card) :
    ((prefixChoices E k).filter (fun l => block d M l = U)).card =
      ((prefixChoices E k).filter (fun l => block d M l = V)).card := by
  obtain ⟨σ, hσ, hUV⟩ := exists_perm_preserving E U V hU hV hc
  have hσ' (x : α) : x ∈ E ↔ σ.symm x ∈ E := by
    simpa only [σ.apply_symm_apply] using (hσ (σ.symm x)).symm
  have hVU : V.image σ.symm = U := by
    rw [← hUV, Finset.image_image]
    simp
  apply Finset.card_bij (fun l _ => l.map σ)
  · intro l hl
    obtain ⟨hl, hb⟩ := Finset.mem_filter.mp hl
    apply Finset.mem_filter.mpr
    refine ⟨map_mem_prefixChoices E k hk σ (fun x => (hσ x).mp) l hl, ?_⟩
    rw [block_map, hb, hUV]
  · intro l hl q hq he
    exact List.map_injective_iff.mpr σ.injective he
  · intro l hl
    obtain ⟨hl, hb⟩ := Finset.mem_filter.mp hl
    refine ⟨l.map σ.symm, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact map_mem_prefixChoices E k hk σ.symm (fun x => (hσ' x).mp) l hl
    · rw [block_map, hb, hVU]
    · simp only [List.map_map, Function.comp_def, σ.apply_symm_apply, List.map_id']

theorem block_mem_powersetCard {α : Type*} [DecidableEq α] (E : Finset α) (k : ℕ)
    (hk : k ≤ E.card) (d M : ℕ) (hbound : d + M ≤ k) (l : List α)
    (hl : l ∈ prefixChoices E k) : block d M l ∈ E.powersetCard M := by
  obtain ⟨hn, hs, hlen⟩ := (mem_prefixChoices E k hk l).mp hl
  apply Finset.mem_powersetCard.mpr
  constructor
  · intro x hx
    apply hs
    apply List.mem_toFinset.mpr
    exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  · have hnd : ((l.drop d).take M).Nodup := hn.drop.take
    rw [block, List.toFinset_card_of_nodup hnd, List.length_take, List.length_drop, hlen]
    exact Nat.min_eq_left (by omega)

theorem prefixChoices_nonempty {α : Type*} [DecidableEq α] (E : Finset α) (k : ℕ) :
    (prefixChoices E k).Nonempty := by
  refine ⟨E.toList.take k, List.mem_toFinset.mpr (List.mem_map.mpr ?_)⟩
  exact ⟨E.toList, List.mem_permutations.mpr (List.Perm.refl _), rfl⟩

theorem prefix_card_eq_mul_fiber {α : Type*} [DecidableEq α] (E : Finset α) (k : ℕ)
    (hk : k ≤ E.card) (d M : ℕ) (hbound : d + M ≤ k) (U : Finset α)
    (hU : U ⊆ E) (hc : U.card = M) :
    (prefixChoices E k).card = Nat.choose E.card M *
      ((prefixChoices E k).filter (fun l => block d M l = U)).card := by
  calc
    _ = ∑ V ∈ E.powersetCard M,
        ((prefixChoices E k).filter (fun l => block d M l = V)).card :=
      Finset.card_eq_sum_card_fiberwise (fun l hl =>
        block_mem_powersetCard E k hk d M hbound l hl)
    _ = ∑ _V ∈ E.powersetCard M,
        ((prefixChoices E k).filter (fun l => block d M l = U)).card := by
      apply Finset.sum_congr rfl
      intro V hV
      obtain ⟨hVE, hVc⟩ := Finset.mem_powersetCard.mp hV
      exact block_fiber_card_eq E k hk d M V U hVE hU (hVc.trans hc.symm)
    _ = _ := by simp [Finset.card_powersetCard]

end SFLean.Full.W.LTX058
