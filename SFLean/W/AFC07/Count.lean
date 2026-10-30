module

public import SFLean.Full.Contrib.AFC.Mesh

@[expose] public section

noncomputable section
open scoped BigOperators

namespace SFLean.Full.W.AFC07

open SFLean.Full.Contrib.AFC SFLean.Full.Thermal.Slab

theorem image_card_le_half {k n : ℕ} (f : Fin (2 * k) → Fin n)
    (hf : ∀ j, (Finset.univ.filter fun a => f a = j).card ≠ 1) :
    (Finset.univ.image f).card ≤ k := by
  classical
  have htwo : ∀ j ∈ Finset.univ.image f,
      2 ≤ (Finset.univ.filter fun a => f a = j).card := by
    intro j hj
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hj
    have hpos : 0 < (Finset.univ.filter fun a => f a = j).card :=
      Finset.card_pos.mpr ⟨a, by simp [ha]⟩
    have hne := hf j
    omega
  have hsum := Finset.sum_le_sum htwo
  have hcard := Finset.card_eq_sum_card_image f Finset.univ
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsum hcard
  omega

theorem word_factors {k n : ℕ} (hk : 0 < k) (f : Fin (2 * k) → Fin n)
    (hf : (Finset.univ.image f).card ≤ k) :
    ∃ (g : Fin k → Fin n) (h : Fin (2 * k) → Fin k), f = g ∘ h := by
  classical
  let s := Finset.univ.image f
  have hs : Fintype.card s ≤ Fintype.card (Fin k) := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using hf
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
  let f' : Fin (2 * k) → s := fun a => ⟨f a, Finset.mem_image.mpr ⟨a, by simp, rfl⟩⟩
  let b : Fin n := f ⟨0, by omega⟩
  refine ⟨Function.extend e Subtype.val (fun _ => b), e ∘ f', ?_⟩
  funext a
  exact (e.injective.extend_apply Subtype.val (fun _ => b) (f' a)).symm

theorem repeatedWords_card_le (q : Parameters) {k : ℕ} (hk : 0 < k) :
    (repeatedWords q k).card ≤ (meshCount q)^k * k^(2*k) := by
  classical
  let compose : ((Fin k → Fin (meshCount q)) × (Fin (2*k) → Fin k)) →
      (Fin (2*k) → Fin (meshCount q)) := fun p => p.1 ∘ p.2
  have hsub : repeatedWords q k ⊆ Finset.univ.image compose := by
    intro f hf
    have hrep := (Finset.mem_filter.mp hf).2
    obtain ⟨g, h, hfac⟩ := word_factors hk f (image_card_le_half f hrep)
    exact Finset.mem_image.mpr ⟨(g, h), Finset.mem_univ _, hfac.symm⟩
  calc
    (repeatedWords q k).card ≤ (Finset.univ.image compose).card :=
      Finset.card_le_card hsub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = (meshCount q)^k * k^(2*k) := by simp

theorem RepeatedWordCountStatement_holds :
    SFLean.Full.Contrib.AFC.RepeatedWordCountStatement := by
  intro k hk
  refine ⟨(2 : ℝ)^k * (k : ℝ)^(2*k),
    mul_pos (pow_pos (by norm_num) _) (pow_pos (Nat.cast_pos.mpr hk) _), ?_⟩
  intro q _hm
  have hcount := repeatedWords_card_le q hk
  calc
    ((repeatedWords q k).card : ℝ) ≤
        (((meshCount q)^k * k^(2*k) : ℕ) : ℝ) := by exact_mod_cast hcount
    _ = (2 : ℝ)^k * (k : ℝ)^(2*k) * (halfMesh q : ℝ)^k := by
      simp only [Nat.cast_mul, Nat.cast_pow, meshCount]
      push_cast
      rw [mul_pow]
      ring

end SFLean.Full.W.AFC07
