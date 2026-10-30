module

public import SFLean.Full.Routes.GeneralDyadic
public import OAI.Analysis.HardSphere.Paths.Index

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.RTW018

open SFLean.Full.Routes
open OAI.HardSphere.DyadicSkeleton (freshScale freshScale_pos)

lemma residue_two (K : ℕ) (hK : 0 < K) (b n : ℤ)
    (hn : b ≤ n) (hn' : n ≤ b + K) (w : ZMod K)
    (hw : (n : ZMod K) = w) :
    n = b + ((w - (b : ZMod K)).val : ℤ) ∨
      n = b + ((w - (b : ZMod K)).val : ℤ) + K := by
  haveI : NeZero K := ⟨by omega⟩
  have he : ((n-b : ℤ) : ZMod K) = w - (b : ZMod K) := by
    simp only [Int.cast_sub, hw]
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_iff K (n-b) (w - (b : ZMod K))).mp he
  have hr := (w - (b : ZMod K)).val_lt
  have hr' : (0 : ℤ) ≤ (w - (b : ZMod K)).val := by positivity
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  have hr'' : ((w - (b : ZMod K)).val : ℤ) < K := by exact_mod_cast hr
  have h0 : 0 ≤ t := by nlinarith
  have h1 : t ≤ 1 := by nlinarith
  have ht' : t = 0 ∨ t = 1 := by omega
  rcases ht' with rfl | rfl
  · left; nlinarith
  · right; nlinarith

lemma affine_floor_volume (A B : ℝ) (hA : 0 < A) (K : ℕ) (hK : 0 < K)
    (hAK : A ≤ K) (w : ZMod K) :
    (volume : Measure unitInterval) {x | (⌊A*(x:ℝ)+B⌋ : ZMod K) = w} ≤
      ENNReal.ofReal (2/A) := by
  let z : ℤ := ⌊B⌋ + ((w - (⌊B⌋ : ZMod K)).val : ℤ)
  have hs : {x : unitInterval | (⌊A*(x:ℝ)+B⌋ : ZMod K) = w} ⊆
      {x | |A*(x:ℝ)+B - ((z:ℝ)+1/2)| ≤ 1/2} ∪
      {x | |A*(x:ℝ)+B - (((z+K:ℤ):ℝ)+1/2)| ≤ 1/2} := by
    intro x hx
    have hlo : B ≤ A*(x:ℝ)+B := by nlinarith [x.property.1]
    have hhi : A*(x:ℝ)+B ≤ B + K := by nlinarith [x.property.2]
    have hflo := Int.floor_mono hlo
    have hfhi := Int.floor_mono hhi
    rw [Int.floor_add_natCast] at hfhi
    obtain he | he := residue_two K hK ⌊B⌋ ⌊A*(x:ℝ)+B⌋ hflo hfhi w hx
    · left
      have h1 := Int.floor_le (A*(x:ℝ)+B)
      have h2 := Int.lt_floor_add_one (A*(x:ℝ)+B)
      change ⌊A*(x:ℝ)+B⌋ = z at he
      rw [he] at h1 h2
      change |A*(x:ℝ)+B - ((z:ℝ)+1/2)| ≤ 1/2
      rw [abs_le]
      constructor <;> linarith
    · right
      have h1 := Int.floor_le (A*(x:ℝ)+B)
      have h2 := Int.lt_floor_add_one (A*(x:ℝ)+B)
      change ⌊A*(x:ℝ)+B⌋ = z+K at he
      rw [he] at h1 h2
      change |A*(x:ℝ)+B - (((z+K:ℤ):ℝ)+1/2)| ≤ 1/2
      rw [abs_le]
      constructor <;> linarith
  calc
    _ ≤ _ := measure_mono hs
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2*(1/2)/A) + ENNReal.ofReal (2*(1/2)/A) :=
      add_le_add (OAI.HardSphere.DyadicSkeleton.affine_interval_volume A B _ (1/2) hA)
        (OAI.HardSphere.DyadicSkeleton.affine_interval_volume A B _ (1/2) hA)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

lemma fresh_length_le (l : ℕ) : 2*freshScale l ≤ (2^l:ℕ) := by
  have hd0 := OAI.HardSphere.DyadicSkeleton.decay_pos
  have hd1 := OAI.HardSphere.DyadicSkeleton.decay_lt_one
  have hc := OAI.HardSphere.DyadicSkeleton.cvel_pos
  have hp : OAI.HardSphere.DyadicSkeleton.decay^l ≤ 1 :=
    pow_le_one₀ hd0.le hd1.le
  have hc1 : 2*OAI.HardSphere.DyadicSkeleton.cvel ≤ 1 := by
    unfold OAI.HardSphere.DyadicSkeleton.cvel
    linarith
  unfold freshScale
  nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ (2^l:ℕ))
    (show 0 ≤ 1-2*OAI.HardSphere.DyadicSkeleton.cvel*
      OAI.HardSphere.DyadicSkeleton.decay^l by nlinarith)]

def periodicCoordinate (K : ℕ) (j : Fin 2) (n : ℕ) (w : ZMod K)
    (ω : Noise) : ℝ≥0∞ :=
  {ω | (⌊position ω j n⌋ : ZMod K) = w}.indicator (fun _ => 1) ω

lemma measurable_periodicCoordinate (K : ℕ) (j : Fin 2) (n : ℕ) (w : ZMod K) :
    Measurable (periodicCoordinate K j n w) := by
  apply measurable_const.indicator
  exact (Int.measurable_floor.comp
    (OAI.HardSphere.DyadicSkeleton.measurable_position j n))
      (Set.to_countable {z : ℤ | (z : ZMod K) = w}).measurableSet

lemma periodicCoordinate_update_other (ω : Noise) (K : ℕ) (j j' : Fin 2)
    (hjj : j' ≠ j) (l b n : ℕ) (w : ZMod K) (x : unitInterval) :
    periodicCoordinate K j' n w (Function.update ω (j,l,b) x) =
      periodicCoordinate K j' n w ω := by
  have he : position (Function.update ω (j,l,b) x) j' n = position ω j' n :=
    OAI.HardSphere.DyadicSkeleton.position_update_other ω j j' hjj l b n x
  simp only [periodicCoordinate, Set.indicator_apply, Set.mem_setOf_eq,
    he]

lemma fresh_periodic_integral (ω : Noise) (K : ℕ) (hK : 0 < K) (j : Fin 2)
    (l b n : ℕ) (hn : (b+1)*2^l ≤ n) (hK' : 2^l ≤ K) (w : ZMod K) :
    (∫⁻ x : unitInterval, periodicCoordinate K j n w (Function.update ω (j,l,b) x)
      ∂(volume : Measure unitInterval)) ≤ ENNReal.ofReal (1/freshScale l) := by
  let A := 2*freshScale l
  let B := position ω j n - 2*freshScale l*(ω (j,l,b):ℝ)
  have he (x : unitInterval) : position (Function.update ω (j,l,b) x) j n =
      A*(x:ℝ)+B := by
    have h := OAI.HardSphere.DyadicSkeleton.position_update_future ω j l b n hn x
    change position (Function.update ω (j,l,b) x) j n - position ω j n =
      freshScale l * (2*((x:ℝ)-(ω (j,l,b):ℝ))) at h
    dsimp only [A,B]
    linarith
  have hm : MeasurableSet {x : unitInterval | (⌊A*(x:ℝ)+B⌋ : ZMod K) = w} := by
    apply (Int.measurable_floor.comp (show Measurable (fun x : unitInterval =>
      A*(x:ℝ)+B) by fun_prop))
        (Set.to_countable {z : ℤ | (z : ZMod K) = w}).measurableSet
  have hfun : (fun x : unitInterval =>
      periodicCoordinate K j n w (Function.update ω (j,l,b) x)) =
      {x : unitInterval | (⌊A*(x:ℝ)+B⌋ : ZMod K) = w}.indicator
        (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    simp only [periodicCoordinate, Set.indicator_apply, Set.mem_setOf_eq, he]
  rw [hfun, lintegral_indicator hm]
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hAK : A ≤ K := (fresh_length_le l).trans (by exact_mod_cast hK')
  refine (affine_floor_volume A B (mul_pos (by norm_num) (freshScale_pos l)) K hK hAK w).trans_eq ?_
  congr 1
  dsimp [A]
  ring

end SFLean.Full.W.RTW018
