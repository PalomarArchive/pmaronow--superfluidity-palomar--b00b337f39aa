module

public import SFLean.W.RTW018.PeriodicInterval

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.RTW018

open SFLean.Full.Routes
open OAI.HardSphere.DyadicSkeleton (freshScale freshScale_pos)

lemma fresh_weighted_periodic_coordinate (K : ℕ) (hK : 0 < K) (j : Fin 2)
    (l b n : ℕ) (hn : (b+1)*2^l ≤ n) (hK' : 2^l ≤ K) (w : ZMod K)
    (H : Noise → ℝ≥0∞) (hH : Measurable H)
    (hinv : ∀ ω x, H (Function.update ω (j,l,b) x) = H ω) :
    (∫⁻ ω, H ω * periodicCoordinate K j n w ω ∂noiseLaw) ≤
      ENNReal.ofReal (1/freshScale l) * ∫⁻ ω, H ω ∂noiseLaw := by
  have hres := OAI.HardSphere.DyadicSkeleton.lintegral_resample (j,l,b)
    (fun ω => H ω * periodicCoordinate K j n w ω)
    (hH.mul (measurable_periodicCoordinate K j n w))
  change (∫⁻ ω, H ω * periodicCoordinate K j n w ω ∂noiseLaw) =
    ∫⁻ ω, ∫⁻ x : unitInterval,
      H (Function.update ω (j,l,b) x) *
        periodicCoordinate K j n w (Function.update ω (j,l,b) x)
          ∂(volume : Measure unitInterval) ∂noiseLaw at hres
  rw [hres]
  simp_rw [hinv]
  calc
    _ = ∫⁻ ω, H ω * ∫⁻ x : unitInterval,
        periodicCoordinate K j n w (Function.update ω (j,l,b) x)
          ∂(volume : Measure unitInterval) ∂noiseLaw := by
      apply lintegral_congr
      intro ω
      exact lintegral_const_mul _ ((measurable_periodicCoordinate K j n w).comp
        (measurable_update ω))
    _ ≤ ∫⁻ ω, H ω * ENNReal.ofReal (1/freshScale l) ∂noiseLaw := by
      apply lintegral_mono
      intro ω
      exact mul_le_mul_right (fresh_periodic_integral ω K hK j l b n hn hK' w) (H ω)
    _ = _ := by rw [lintegral_mul_const _ hH, mul_comm]

def periodicPair (K n : ℕ) (w : Fin 2 → ZMod K) (ω : Noise) : ℝ≥0∞ :=
  periodicCoordinate K 0 n (w 0) ω * periodicCoordinate K 1 n (w 1) ω

lemma measurable_periodicPair (K n : ℕ) (w : Fin 2 → ZMod K) :
    Measurable (periodicPair K n w) :=
  (measurable_periodicCoordinate K 0 n (w 0)).mul
    (measurable_periodicCoordinate K 1 n (w 1))

lemma periodicPair_eq_indicator (K n : ℕ) (w : Fin 2 → ZMod K) :
    periodicPair K n w =
      {ω : Noise | (fun j => (⌊position ω j n⌋ : ZMod K)) = w}.indicator
        (fun _ => (1 : ℝ≥0∞)) := by
  funext ω
  have he : (fun j => (⌊position ω j n⌋ : ZMod K)) = w ↔
      (⌊position ω 0 n⌋ : ZMod K) = w 0 ∧ (⌊position ω 1 n⌋ : ZMod K) = w 1 := by
    simp only [funext_iff, Fin.forall_fin_two]
  simp only [periodicPair, periodicCoordinate, Set.indicator_apply, Set.mem_setOf_eq, he]
  split_ifs <;> simp_all

lemma fresh_weighted_periodic_pair (K : ℕ) (hK : 0 < K) (l b n : ℕ)
    (hn : (b+1)*2^l ≤ n) (hK' : 2^l ≤ K) (w : Fin 2 → ZMod K)
    (H : Noise → ℝ≥0∞) (hH : Measurable H)
    (hinv : ∀ j : Fin 2, ∀ ω x, H (Function.update ω (j,l,b) x) = H ω) :
    (∫⁻ ω, H ω * periodicPair K n w ω ∂noiseLaw) ≤
      ENNReal.ofReal (1/freshScale l)^2 * ∫⁻ ω, H ω ∂noiseLaw := by
  let a := ENNReal.ofReal (1/freshScale l)
  calc
    _ = ∫⁻ ω, (H ω * periodicCoordinate K 1 n (w 1) ω) *
        periodicCoordinate K 0 n (w 0) ω ∂noiseLaw := by
      apply lintegral_congr
      intro ω
      simp only [periodicPair]
      ring
    _ ≤ a * ∫⁻ ω, H ω * periodicCoordinate K 1 n (w 1) ω ∂noiseLaw :=
      fresh_weighted_periodic_coordinate K hK 0 l b n hn hK' (w 0) _
        (hH.mul (measurable_periodicCoordinate K 1 n (w 1))) (by
          intro ω x
          rw [hinv 0, periodicCoordinate_update_other ω K 0 1 (by decide)])
    _ ≤ a * (a * ∫⁻ ω, H ω ∂noiseLaw) :=
      mul_le_mul_right (fresh_weighted_periodic_coordinate K hK 1 l b n hn hK'
        (w 1) H hH (hinv 1)) a
    _ = _ := by ring

lemma fresh_periodic_gap_bound (k l : ℕ) (hk : 0 < k) (hk' : k ≤ 4*2^l) :
    (1/freshScale l)^2 ≤ 4*cdensity^2*(k:ℝ)^(-(3:ℝ)/2) := by
  have hd : 0 < (2:ℝ)^l := by positivity
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have h4 : ((4:ℝ)^((3:ℝ)/4))^2 = 8 := by
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,
      ← Real.rpow_natCast_mul (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have h4' : (4:ℝ)^((3:ℝ)/2) = 8 := by
    calc
      _ = ((4:ℝ)^((3:ℝ)/4))^2 := by
        convert (Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4) (3/4) 2) using 1 <;>
          norm_num
      _ = _ := h4
  have hpow : (k:ℝ)^((3:ℝ)/2) ≤ 8*((2:ℝ)^l)^((3:ℝ)/2) := by
    have hg : (k:ℝ) ≤ 4*(2:ℝ)^l := by exact_mod_cast hk'
    calc
      _ ≤ (4*(2:ℝ)^l)^((3:ℝ)/2) :=
        Real.rpow_le_rpow hk0.le hg (by norm_num)
      _ = _ := by rw [Real.mul_rpow (by norm_num) hd.le, h4']
  have hc : 0 < cvel := OAI.HardSphere.DyadicSkeleton.cvel_pos
  have he : 4*cdensity^2 = 8/cvel^2 := by
    unfold cdensity
    rw [div_pow, h4]
    field_simp
    <;> ring
  rw [he, div_pow, OAI.HardSphere.DyadicSkeleton.freshScale_sq]
  simp only [one_pow]
  change 1/(cvel^2*((2:ℝ)^l)^((3:ℝ)/2)) ≤ _
  rw [show -(3:ℝ)/2 = -((3:ℝ)/2) by ring, Real.rpow_neg hk0.le,
    ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ 8*((2:ℝ)^l)^((3:ℝ)/2) := by simpa using hpow
    _ = _ := by field_simp

end SFLean.Full.W.RTW018
