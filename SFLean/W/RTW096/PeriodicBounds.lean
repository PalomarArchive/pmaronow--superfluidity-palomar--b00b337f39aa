module

public import SFLean.W.RTW096.EventBounds
public import SFLean.Full.Routes.Splits
public import SFLean.Full.Routes.DonorProofs

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.RTW096

open SFLean.Full.Routes

def coordinateIndicator (j : Fin 2) (n : ℕ) (D : Set ℝ) (ω : Noise) : ℝ≥0∞ :=
  ((fun z : Noise => position z j n) ⁻¹' D).indicator (fun _ => 1) ω

lemma measurable_coordinateIndicator (j : Fin 2) (n : ℕ) (D : Set ℝ)
    (hD : MeasurableSet D) : Measurable (coordinateIndicator j n D) := by
  apply measurable_const.indicator
  exact hD.preimage (OAI.HardSphere.DyadicSkeleton.measurable_position j n)

lemma coordinateIndicator_update_other (j j' : Fin 2) (hjj : j' ≠ j)
    (l b n : ℕ) (D : Set ℝ) (ω : Noise) (t : unitInterval) :
    coordinateIndicator j' n D (Function.update ω (j,l,b) t) =
      coordinateIndicator j' n D ω := by
  have he : position (Function.update ω (j,l,b) t) j' n = position ω j' n :=
    OAI.HardSphere.DyadicSkeleton.position_update_other ω j j' hjj l b n t
  simp only [coordinateIndicator, Set.indicator_apply, Set.mem_preimage, he]

lemma fresh_coordinate_indicator (u k l b : ℕ) (j : Fin 2)
    (hf : freshAffine u k l b j) (D : Set ℝ) (hD : MeasurableSet D) (p : ℝ≥0∞)
    (hinterval : ∀ y : ℝ, (volume : Measure unitInterval)
      {t | cvel * (2:ℝ)^((3:ℝ)*l/4) * (2*(t:ℝ)-1) + y ∈ D} ≤ p)
    (ω : Noise) :
    (∫⁻ t : unitInterval, coordinateIndicator j (u+k) D
      (Function.update ω (j,l,b) t) ∂volume) ≤ p := by
  obtain ⟨Y, _, hY, hpos⟩ := hf
  have he (t : unitInterval) : position (Function.update ω (j,l,b) t) j (u+k) =
      cvel * (2:ℝ)^((3:ℝ)*l/4) * (2*(t:ℝ)-1) + Y ω := by
    rw [hpos, hY]
    simp only [uniform, Function.update_self]
  have hm : MeasurableSet {t : unitInterval |
      cvel * (2:ℝ)^((3:ℝ)*l/4) * (2*(t:ℝ)-1) + Y ω ∈ D} := by
    apply hD.preimage
    fun_prop
  simp only [coordinateIndicator, Set.indicator_apply, Set.mem_preimage, he]
  change (∫⁻ t : unitInterval,
    {t : unitInterval | cvel * (2:ℝ)^((3:ℝ)*l/4) * (2*(t:ℝ)-1) + Y ω ∈ D}.indicator
      (fun _ => 1) t ∂volume) ≤ p
  rw [lintegral_indicator hm]
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
  exact hinterval (Y ω)

lemma fresh_weighted_indicator (u k l b : ℕ) (j : Fin 2)
    (hf : freshAffine u k l b j) (D : Set ℝ) (hD : MeasurableSet D) (p : ℝ≥0∞)
    (hinterval : ∀ y : ℝ, (volume : Measure unitInterval)
      {t | cvel * (2:ℝ)^((3:ℝ)*l/4) * (2*(t:ℝ)-1) + y ∈ D} ≤ p)
    (H : Noise → ℝ≥0∞) (hH : Measurable H)
    (hinv : ∀ ω t, H (Function.update ω (j,l,b) t) = H ω) :
    (∫⁻ ω, H ω * coordinateIndicator j (u+k) D ω ∂noiseLaw) ≤
      p * ∫⁻ ω, H ω ∂noiseLaw := by
  have hres : (∫⁻ ω, H ω * coordinateIndicator j (u+k) D ω ∂noiseLaw) =
      ∫⁻ ω, ∫⁻ t : unitInterval, H (Function.update ω (j,l,b) t) *
        coordinateIndicator j (u+k) D (Function.update ω (j,l,b) t) ∂volume ∂noiseLaw :=
    OAI.HardSphere.DyadicSkeleton.lintegral_resample (j,l,b)
      (fun ω => H ω * coordinateIndicator j (u+k) D ω)
      (hH.mul (measurable_coordinateIndicator j (u+k) D hD))
  rw [hres]
  simp_rw [hinv]
  calc
    _ = ∫⁻ ω, H ω * ∫⁻ t : unitInterval,
        coordinateIndicator j (u+k) D (Function.update ω (j,l,b) t) ∂volume ∂noiseLaw := by
      apply lintegral_congr
      intro ω
      exact lintegral_const_mul _
        ((measurable_coordinateIndicator j (u+k) D hD).comp (measurable_update ω))
    _ ≤ ∫⁻ ω, H ω * p ∂noiseLaw := by
      apply lintegral_mono
      intro ω
      exact mul_le_mul_right (fresh_coordinate_indicator u k l b j hf D hD p hinterval ω) _
    _ = _ := by rw [lintegral_mul_const _ hH, mul_comm]

lemma fresh_weighted_indicators (u k l b : ℕ) (hf : ∀ j, freshAffine u k l b j)
    (D : Fin 2 → Set ℝ) (hD : ∀ j, MeasurableSet (D j)) (p : ℝ≥0∞)
    (hinterval : ∀ (j : Fin 2) (y : ℝ), (volume : Measure unitInterval)
      {t | cvel * (2:ℝ)^((3:ℝ)*l/4) * (2*(t:ℝ)-1) + y ∈ D j} ≤ p)
    (H : Noise → ℝ≥0∞) (hH : Measurable H)
    (hinv : ∀ j : Fin 2, ∀ ω t, H (Function.update ω (j,l,b) t) = H ω) :
    (∫⁻ ω, H ω * (coordinateIndicator 0 (u+k) (D 0) ω *
      coordinateIndicator 1 (u+k) (D 1) ω) ∂noiseLaw) ≤
      p^2 * ∫⁻ ω, H ω ∂noiseLaw := by
  calc
    _ = ∫⁻ ω, (H ω * coordinateIndicator 1 (u+k) (D 1) ω) *
        coordinateIndicator 0 (u+k) (D 0) ω ∂noiseLaw := by
      apply lintegral_congr; intro ω; ring
    _ ≤ p * ∫⁻ ω, H ω * coordinateIndicator 1 (u+k) (D 1) ω ∂noiseLaw :=
      fresh_weighted_indicator u k l b 0 (hf 0) (D 0) (hD 0) p (hinterval 0) _
        (hH.mul (measurable_coordinateIndicator 1 (u+k) (D 1) (hD 1))) (by
          intro ω t
          rw [hinv 0, coordinateIndicator_update_other 0 1 (by decide)])
    _ ≤ p * (p * ∫⁻ ω, H ω ∂noiseLaw) :=
      mul_le_mul_right
        (fresh_weighted_indicator u k l b 1 (hf 1) (D 1) (hD 1) p (hinterval 1) H hH
          (hinv 1)) p
    _ = _ := by ring

lemma fresh_rectangle_event (u k l b : ℕ) (hb : u ≤ b * 2^l)
    (hf : ∀ j, freshAffine u k l b j)
    (D : Fin 2 → Set ℝ) (hD : ∀ j, MeasurableSet (D j)) (p : ℝ≥0∞)
    (hinterval : ∀ (j : Fin 2) (y : ℝ), (volume : Measure unitInterval)
      {t | cvel * (2:ℝ)^((3:ℝ)*l/4) * (2*(t:ℝ)-1) + y ∈ D j} ≤ p)
    (A : Set Noise) (hA : MeasurableSet[revealed u] A) :
    noiseLaw (A ∩ {ω | ∀ j, position ω j (u+k) ∈ D j}) ≤ p^2 * noiseLaw A := by
  let H : Noise → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hH : Measurable H := measurable_const.indicator (revealed_le u A hA)
  have hinv : ∀ j : Fin 2, ∀ ω t, H (Function.update ω (j,l,b) t) = H ω := by
    intro j ω t
    simp only [H, Set.indicator_apply, revealed_event_update u l b hb hA j ω t]
  have he : (fun ω => H ω * (coordinateIndicator 0 (u+k) (D 0) ω *
      coordinateIndicator 1 (u+k) (D 1) ω)) =
      (A ∩ {ω | ∀ j, position ω j (u+k) ∈ D j}).indicator (fun _ => 1) := by
    funext ω
    by_cases ha : ω ∈ A <;>
      by_cases h0 : position ω 0 (u+k) ∈ D 0 <;>
      by_cases h1 : position ω 1 (u+k) ∈ D 1 <;>
      simp [H, coordinateIndicator, Set.indicator_apply, Fin.forall_fin_two, ha, h0, h1]
  have hE : MeasurableSet {ω : Noise | ∀ j, position ω j (u+k) ∈ D j} := by
    simp only [Fin.forall_fin_two, Set.setOf_and]
    exact ((hD 0).preimage (OAI.HardSphere.DyadicSkeleton.measurable_position 0 (u+k))).inter
      ((hD 1).preimage (OAI.HardSphere.DyadicSkeleton.measurable_position 1 (u+k)))
  have h := fresh_weighted_indicators u k l b hf D hD p hinterval H hH hinv
  rw [he, lintegral_indicator (revealed_le u A hA |>.inter hE)] at h
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  simpa only [H, lintegral_indicator (revealed_le u A hA), lintegral_const,
    Measure.restrict_apply_univ, one_mul] using h

lemma fresh_interval_le_period (l K : ℕ) (hK : 2^l ≤ K) :
    2 * (cvel * (2:ℝ)^((3:ℝ)*l/4)) ≤ K := by
  have hd : 0 < decay := OAI.HardSphere.DyadicSkeleton.decay_pos
  have hc : 2*cvel ≤ 1 := by unfold cvel; linarith
  calc
    _ = (2*cvel) * (2:ℝ)^((3:ℝ)*l/4) := by ring
    _ ≤ (2:ℝ)^((3:ℝ)*l/4) := mul_le_of_le_one_left (by positivity) hc
    _ ≤ (2:ℝ)^(l:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) l])
    _ = (2^l : ℕ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ K := by exact_mod_cast hK

lemma dyadic_periodic_of_fresh (ha : FreshAffineStatement) (hs : FreshScaleBoundStatement)
    (hi : UniformPeriodicIntervalStatement) : DyadicPeriodicStatement := by
  letI : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  intro u k K hk hkK w
  obtain ⟨l,b,hb,hend,hscale,hsmall⟩ := freshBlock_proved u k hk
  let a : ℝ := cvel * (2:ℝ)^((3:ℝ)*l/4)
  have ha0 : 0 < a := mul_pos OAI.HardSphere.DyadicSkeleton.cvel_pos (by positivity)
  have haK : 2*a ≤ K := fresh_interval_le_period l K (hsmall.trans hkK)
  let D : Fin 2 → Set ℝ := fun j => {x | ((⌊x⌋ : ℤ) : ZMod K) = w j}
  have hD (j : Fin 2) : MeasurableSet (D j) := by
    exact (Set.to_countable {z : ℤ | (z : ZMod K) = w j}).measurableSet.preimage
      Int.measurable_floor
  have hinterval (j : Fin 2) (y : ℝ) : (volume : Measure unitInterval)
      {t | a * (2*(t:ℝ)-1) + y ∈ D j} ≤ ENNReal.ofReal (2/(2*a)) :=
    hi K (hk.trans hkK) a y ha0 haK (w j)
  have hp : (ENNReal.ofReal (2/(2*a)))^2 ≤
      ENNReal.ofReal (4 * cdensity^2 * (k:ℝ)^(-(3:ℝ)/2)) := by
    have hscale' := hs k l hk hscale
    rw [mul_assoc (2 : ℝ)] at hscale'
    change ((2*a)⁻¹)^2 ≤ cdensity^2 * (k:ℝ)^(-(3:ℝ)/2) at hscale'
    have hr : (2/(2*a))^2 ≤ 4 * cdensity^2 * (k:ℝ)^(-(3:ℝ)/2) := by
      calc
        _ = 4 * ((2*a)⁻¹)^2 := by ring
        _ ≤ 4 * (cdensity^2 * (k:ℝ)^(-(3:ℝ)/2)) :=
          mul_le_mul_of_nonneg_left hscale' (by norm_num)
        _ = _ := by ring
    rw [← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal hr
  have hE : MeasurableSet {z : Noise |
      (fun j => ((⌊position z j (u+k)⌋ : ℤ) : ZMod K)) = w} := by
    simp only [funext_iff, Fin.forall_fin_two, Set.setOf_and]
    exact ((hD 0).preimage (OAI.HardSphere.DyadicSkeleton.measurable_position 0 (u+k))).inter
      ((hD 1).preimage (OAI.HardSphere.DyadicSkeleton.measurable_position 1 (u+k)))
  have hbound (A : Set Noise) (hA : MeasurableSet[revealed u] A) :
      noiseLaw (A ∩ {z : Noise |
        (fun j => ((⌊position z j (u+k)⌋ : ℤ) : ZMod K)) = w}) ≤
        ENNReal.ofReal (4*cdensity^2*(k:ℝ)^(-(3:ℝ)/2)) * noiseLaw A := by
    have h := fresh_rectangle_event u k l b hb (ha u k l b hk hb hend) D hD
      (ENNReal.ofReal (2/(2*a))) hinterval A hA
    have he : {z : Noise | ∀ j, position z j (u+k) ∈ D j} =
        {z | (fun j => ((⌊position z j (u+k)⌋ : ℤ) : ZMod K)) = w} := by
      ext z
      simp only [Set.mem_setOf_eq, D, funext_iff]
    rw [he] at h
    exact h.trans (mul_le_mul_left hp (noiseLaw A))
  simpa only [Set.mem_setOf_eq] using
    condExp_event_le noiseLaw (revealed u) (revealed_le u) hE
      (4*cdensity^2*(k:ℝ)^(-(3:ℝ)/2)) (by positivity) hbound

end SFLean.Full.W.RTW096
