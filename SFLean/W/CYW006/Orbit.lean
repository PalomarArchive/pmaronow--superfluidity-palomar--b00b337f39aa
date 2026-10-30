module

public import SFLean.Full.Cycles.GeometryNodes

@[expose] public section

noncomputable section

namespace SFLean.Full.W.CYW006
open SFLean.Full.Cycles

theorem orbit_fixed {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N)
    (h : π i = i) : orbit π i = {i} := by
  ext j
  simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hj => (hj.eq_of_left h).symm, fun hj => hj ▸ Equiv.Perm.SameCycle.refl π i⟩

theorem orbit_support {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N)
    (h : π i ≠ i) : orbit π i = (π.cycleOf i).support := by
  ext j
  simp [orbit, Equiv.Perm.mem_support_cycleOf_iff' h]

theorem OrbitEnumerationStatement_holds : SFLean.Full.Cycles.OrbitEnumerationStatement := by
  classical
  intro N π i
  by_cases h : π i = i
  · have hl : cycleLength π i = 1 := by simp [cycleLength, orbit_fixed π i h]
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
    · intro j
      simp only [orbit_fixed π i h, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨⟨0, by omega⟩, by simp [cycleLabels]⟩
      · rintro ⟨k, hk⟩
        simpa [cycleLabels, Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h] using hk.symm
    · simpa [hl] using h
  · have hl : cycleLength π i = (π.cycleOf i).support.card := by
      rw [cycleLength, orbit_support π i h]
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      apply Fin.ext
      have he : (π ^ (a.val : ℤ)) i = (π ^ (b.val : ℤ)) i := by
        simpa [cycleLabels] using hab
      have hm := (Equiv.Perm.zpow_eq_zpow_on_iff π h).mp he
      have ha : (a.val : ℤ) < ((π.cycleOf i).support.card : ℤ) := by
        exact_mod_cast (show a.val < (π.cycleOf i).support.card by simpa [hl] using a.isLt)
      have hb : (b.val : ℤ) < ((π.cycleOf i).support.card : ℤ) := by
        exact_mod_cast (show b.val < (π.cycleOf i).support.card by simpa [hl] using b.isLt)
      rw [Int.emod_eq_of_lt (by positivity) ha, Int.emod_eq_of_lt (by positivity) hb] at hm
      exact_mod_cast hm
    · intro j
      simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        obtain ⟨k, hk, he⟩ := hj.exists_pow_eq_of_mem_support (Equiv.Perm.mem_support.mpr h)
        exact ⟨⟨k, by omega⟩, he⟩
      · rintro ⟨k, rfl⟩
        exact (Equiv.Perm.SameCycle.refl π i).pow_right
    · rw [hl, ← (Equiv.Perm.isCycle_cycleOf π h).orderOf,
        ← Equiv.Perm.cycleOf_pow_apply_self π, pow_orderOf_eq_one]
      rfl

end SFLean.Full.W.CYW006
