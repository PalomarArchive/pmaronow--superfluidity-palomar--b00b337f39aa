module

public import SFLean.W.RTW018.WeightedPeriodic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.RTW018

open SFLean.Full.Routes

lemma revealed_le (u : ℕ) : revealed u ≤ (inferInstance : MeasurableSpace Noise) := by
  exact iSup_le fun q => iSup_le fun _ => (measurable_pi_apply q).comap_le

lemma revealed_invariant (u l b : ℕ) (hb : u ≤ b*2^l)
    (A : Set Noise) (hA : MeasurableSet[revealed u] A) (j : Fin 2)
    (ω : Noise) (x : unitInterval) :
    Function.update ω (j,l,b) x ∈ A ↔ ω ∈ A := by
  let d : Noise → Noise := fun η => Function.update η (j,l,b) (0 : unitInterval)
  have hle : revealed u ≤ MeasurableSpace.comap d inferInstance := by
    apply iSup_le
    intro q
    apply iSup_le
    intro hq
    apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun η : Noise => η q) (measurable_pi_apply q)
    funext η
    have hne : q ≠ (j,l,b) := by
      intro he
      subst q
      exact (not_lt_of_ge hb) hq
    simp only [Function.comp_apply, d, Function.update_of_ne hne]
  obtain ⟨E, hE, he⟩ := hle A hA
  rw [← he]
  simp only [Set.mem_preimage, d, Function.update_idem]

def periodicEvent (K n : ℕ) (w : Fin 2 → ZMod K) : Set Noise :=
  {ω | (fun j => (⌊position ω j n⌋ : ZMod K)) = w}

lemma measurableSet_periodicEvent (K n : ℕ) (w : Fin 2 → ZMod K) :
    MeasurableSet (periodicEvent K n w) := by
  have he : periodicEvent K n w =
      {ω | (⌊position ω 0 n⌋ : ZMod K) = w 0} ∩
      {ω | (⌊position ω 1 n⌋ : ZMod K) = w 1} := by
    ext ω
    simp only [periodicEvent, Set.mem_setOf_eq, funext_iff, Fin.forall_fin_two,
      Set.mem_inter_iff]
  rw [he]
  apply MeasurableSet.inter
  · exact (Int.measurable_floor.comp
      (OAI.HardSphere.DyadicSkeleton.measurable_position 0 n))
        (Set.to_countable {z : ℤ | (z : ZMod K) = w 0}).measurableSet
  · exact (Int.measurable_floor.comp
      (OAI.HardSphere.DyadicSkeleton.measurable_position 1 n))
        (Set.to_countable {z : ℤ | (z : ZMod K) = w 1}).measurableSet

lemma canonical_periodic_domination (u k K : ℕ) (hk : 1 ≤ k) (hkK : k ≤ K)
    (w : Fin 2 → ZMod K) (A : Set Noise) (hA : MeasurableSet[revealed u] A) :
    noiseLaw (A ∩ periodicEvent K (u+k) w) ≤
      ENNReal.ofReal (4*cdensity^2*(k:ℝ)^(-(3:ℝ)/2)) * noiseLaw A := by
  obtain ⟨l,b,h1,h2,h3⟩ := OAI.HardSphere.DyadicSkeleton.exists_fresh_block u k (by omega)
  have h4 : 2^l ≤ k := by nlinarith
  have hK : 0 < K := by omega
  have hAm : MeasurableSet A := (revealed_le u) A hA
  let H : Noise → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hH : Measurable H := measurable_const.indicator hAm
  have hinv (j : Fin 2) (ω : Noise) (x : unitInterval) :
      H (Function.update ω (j,l,b) x) = H ω := by
    simp only [H, Set.indicator_apply, revealed_invariant u l b h1 A hA j ω x]
  have h := fresh_weighted_periodic_pair K hK l b (u+k) h2
    (h4.trans hkK) w H hH hinv
  have he : (fun ω => H ω * periodicPair K (u+k) w ω) =
      (A ∩ periodicEvent K (u+k) w).indicator (fun _ => (1 : ℝ≥0∞)) := by
    rw [periodicPair_eq_indicator]
    funext ω
    simp only [H, periodicEvent, Set.indicator_apply, Set.mem_inter_iff,
      Set.mem_setOf_eq]
    split_ifs <;> simp_all
  rw [he, lintegral_indicator (hAm.inter (measurableSet_periodicEvent K (u+k) w)),
    lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  have hHi : (∫⁻ ω, H ω ∂noiseLaw) = noiseLaw A := by
    dsimp only [H]
    rw [lintegral_indicator hAm]
    simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
  rw [hHi] at h
  refine h.trans (mul_le_mul' ?_ le_rfl)
  rw [← ENNReal.ofReal_pow (one_div_nonneg.mpr
    (OAI.HardSphere.DyadicSkeleton.freshScale_pos l).le)]
  exact ENNReal.ofReal_le_ofReal (fresh_periodic_gap_bound k l (by omega) h3)

end SFLean.Full.W.RTW018
