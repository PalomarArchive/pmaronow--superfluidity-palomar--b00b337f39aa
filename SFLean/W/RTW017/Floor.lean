module

public import SFLean.Full.Routes.GeneralDyadic
public import OAI.Analysis.HardSphere.Paths.Index

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.RTW017

open SFLean.Full.Routes

theorem revealed_le (u : ℕ) : revealed u ≤ (inferInstance : MeasurableSpace Noise) := by
  refine iSup_le fun q => iSup_le fun _ => ?_
  exact (measurable_pi_apply q).comap_le

theorem revealed_event_update (u l b : ℕ) (hb : u ≤ b*2^l)
    (A : Set Noise) (hA : MeasurableSet[revealed u] A)
    (j : Fin 2) (ω : Noise) (x : unitInterval) :
    Function.update ω (j,l,b) x ∈ A ↔ ω ∈ A := by
  let Q := {q : Fin 2 × ℕ × ℕ // q.2.2 * 2^q.2.1 < u}
  let P : Noise → Q → unitInterval := fun z q => z q.val
  have hp : revealed u ≤ MeasurableSpace.comap P inferInstance := by
    refine iSup_le fun q => iSup_le fun hq => ?_
    exact ((measurable_pi_apply (⟨q,hq⟩ : Q)).comp (comap_measurable P)).comap_le
  obtain ⟨B, _, hB⟩ := hp A hA
  have he : P (Function.update ω (j,l,b) x) = P ω := by
    funext q
    have hne : q.val ≠ (j,l,b) := by
      intro h
      have hq := q.property
      rw [h] at hq
      exact (not_lt_of_ge hb) hq
    exact Function.update_of_ne hne x ω
  rw [← hB]
  change P (Function.update ω (j,l,b) x) ∈ B ↔ P ω ∈ B
  rw [he]

def floorAtom (n : ℕ) (w : Fin 2 → ℤ) : Set Noise :=
  {ω | (fun j => ⌊position ω j n / 8⌋) = w}

theorem measurable_floorAtom (n : ℕ) (w : Fin 2 → ℤ) :
    MeasurableSet (floorAtom n w) := by
  apply measurableSet_eq_fun _ measurable_const
  apply Measurable.of_eval
  intro j
  exact (OAI.HardSphere.DyadicSkeleton.measurable_position j n).div_const 8 |>.floor

theorem floorAtom_test_le (n : ℕ) (w : Fin 2 → ℤ) (ω : Noise) :
    (floorAtom n w).indicator (fun _ => (1:ℝ≥0∞)) ω ≤
      OAI.HardSphere.DyadicSkeleton.nearTest n (fun j => 8*(w j:ℝ)+4) 4 ω := by
  by_cases hw : ω ∈ floorAtom n w
  · have hcoord (j : Fin 2) : |position ω j n - (8*(w j:ℝ)+4)| ≤ 4 := by
      have hj := congrFun hw j
      have hlo := Int.floor_le (position ω j n/8)
      have hhi := Int.lt_floor_add_one (position ω j n/8)
      rw [hj] at hlo hhi
      rw [abs_le]
      constructor <;> linarith
    simp only [Set.indicator_of_mem hw]
    change 1 ≤ OAI.HardSphere.DyadicSkeleton.coordinateTest 0 n _ 4 ω *
      OAI.HardSphere.DyadicSkeleton.coordinateTest 1 n _ 4 ω
    have hcoord' (j : Fin 2) :
        |OAI.HardSphere.DyadicSkeleton.position ω j n - (8*(w j:ℝ)+4)| ≤ 4 := hcoord j
    simp [OAI.HardSphere.DyadicSkeleton.coordinateTest, hcoord']
  · simp only [Set.indicator_of_notMem hw]
    exact bot_le

theorem floor_scale_bound (k l : ℕ) (hk : 1 ≤ k) (hkl : k ≤ 4 * 2^l) :
    (4 / OAI.HardSphere.DyadicSkeleton.freshScale l)^2 ≤
      64 * cdensity^2 * (k:ℝ)^(-(3:ℝ)/2) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hd : 0 < (2:ℝ)^l := by positivity
  have hc : 0 < cvel := OAI.HardSphere.DyadicSkeleton.cvel_pos
  have hp : (k:ℝ)^((3:ℝ)/2) ≤ (4:ℝ)^((3:ℝ)/2) *
      ((2:ℝ)^l)^((3:ℝ)/2) := by
    calc
      _ ≤ (4*(2:ℝ)^l)^((3:ℝ)/2) :=
        Real.rpow_le_rpow hk'.le (by exact_mod_cast hkl) (by norm_num)
      _ = _ := Real.mul_rpow (by norm_num) hd.le
  have hcd : cdensity^2 = (4:ℝ)^((3:ℝ)/2) / (4*cvel^2) := by
    rw [cdensity, div_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
    ring
  rw [div_pow, OAI.HardSphere.DyadicSkeleton.freshScale_sq]
  change 4^2 / (cvel^2 * ((2:ℝ)^l)^((3:ℝ)/2)) ≤ _
  rw [hcd, show -(3:ℝ)/2 = -((3:ℝ)/2) by ring, Real.rpow_neg hk'.le]
  have hp' : 0 < (k:ℝ)^((3:ℝ)/2) := Real.rpow_pos_of_pos hk' _
  have hd' : 0 < ((2:ℝ)^l)^((3:ℝ)/2) := Real.rpow_pos_of_pos hd _
  apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hc) hd')).2
  calc
    _ ≤ 16 * ((4:ℝ)^((3:ℝ)/2) * ((2:ℝ)^l)^((3:ℝ)/2)) /
        (k:ℝ)^((3:ℝ)/2) := by
      rw [le_div_iff₀ hp']
      nlinarith [hp]
    _ = _ := by field_simp; ring

theorem canonical_atom_bound (u k : ℕ) (hk : 1 ≤ k) (w : Fin 2 → ℤ)
    (A : Set Noise) (hA : MeasurableSet[revealed u] A) :
    noiseLaw (A ∩ floorAtom (u+k) w) ≤
      ENNReal.ofReal (64*cdensity^2*(k:ℝ)^(-(3:ℝ)/2)) * noiseLaw A := by
  obtain ⟨l,b,hu,hf,hkl⟩ :=
    OAI.HardSphere.DyadicSkeleton.exists_fresh_block u k hk
  let H : Noise → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hAm : MeasurableSet A := revealed_le u A hA
  have hH : Measurable H := measurable_const.indicator hAm
  have hinv (j : Fin 2) (ω : Noise) (x : unitInterval) :
      H (Function.update ω (j,l,b) x) = H ω := by
    simp only [H, Set.indicator_apply]
    rw [revealed_event_update u l b hu A hA]
  have hraw := OAI.HardSphere.DyadicSkeleton.fresh_weighted_pair l b (u+k) hf
    (fun j => 8*(w j:ℝ)+4) 4 H hH hinv
  have hid : (fun ω => H ω * (floorAtom (u+k) w).indicator (fun _ => (1:ℝ≥0∞)) ω) =
      (A ∩ floorAtom (u+k) w).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext ω
    simp only [H, Set.indicator_apply, Set.mem_inter_iff]
    split_ifs <;> simp_all
  have hleft : noiseLaw (A ∩ floorAtom (u+k) w) ≤
      ∫⁻ ω, H ω * OAI.HardSphere.DyadicSkeleton.nearTest
        (u+k) (fun j => 8*(w j:ℝ)+4) 4 ω ∂noiseLaw := by
    calc
      _ = ∫⁻ ω, H ω * (floorAtom (u+k) w).indicator (fun _ => (1:ℝ≥0∞)) ω
          ∂noiseLaw := by
        rw [hid, lintegral_indicator (hAm.inter (measurable_floorAtom (u+k) w))]
        simp
      _ ≤ _ := lintegral_mono fun ω => mul_le_mul_right (floorAtom_test_le (u+k) w ω) _
  have hscale : ENNReal.ofReal (4 / OAI.HardSphere.DyadicSkeleton.freshScale l)^2 ≤
      ENNReal.ofReal (64*cdensity^2*(k:ℝ)^(-(3:ℝ)/2)) := by
    rw [← ENNReal.ofReal_pow (div_nonneg (by norm_num)
      (OAI.HardSphere.DyadicSkeleton.freshScale_pos l).le)]
    exact ENNReal.ofReal_le_ofReal (floor_scale_bound k l hk hkl)
  have hmass : (∫⁻ ω, H ω ∂noiseLaw) = noiseLaw A := by
    rw [lintegral_indicator hAm]
    simp
  exact hleft.trans (hraw.trans (by
    change _ * (∫⁻ ω, H ω ∂noiseLaw) ≤ _
    rw [hmass]
    exact mul_le_mul_left hscale _))

end SFLean.Full.W.RTW017
