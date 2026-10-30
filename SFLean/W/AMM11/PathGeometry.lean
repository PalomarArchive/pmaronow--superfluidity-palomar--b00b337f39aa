module

public import SFLean.W.AMM11.ExitGeometry

@[expose] public section

noncomputable section
open Classical Set
namespace SFLean.Full.W.AMM11
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab
open SFLean.Full.W.F2SAN005 (clampTime_eq)

def flipTime (a : Time) : Time :=
  ⟨1-a.val, by constructor <;> linarith [a.property.1, a.property.2]⟩

def midTime : Time := ⟨1/2, by norm_num, by norm_num⟩

theorem flipTime_flip (a : Time) : flipTime (flipTime a) = a := by
  apply Subtype.ext
  simp [flipTime]

theorem reversed_apply (z : SinglePath) (a : Time) : reversed z a = z (flipTime a) := by
  change z (clampTime (flipTime a).val) = z (flipTime a)
  rw [clampTime_eq]

theorem flipTime_mid : flipTime midTime = midTime := by
  apply Subtype.ext
  norm_num [flipTime, midTime]

theorem flipTime_zero : flipTime zeroTime = oneTime := by
  apply Subtype.ext
  norm_num [flipTime, zeroTime, oneTime]

theorem second_half_displacement (h : ExitCountFiniteStatement) (z : SinglePath)
    (a : Time) (ha : (1/2 : ℝ) ≤ a.val) :
    ‖z a-z oneTime‖ ≤ (halfExitCount (reversed z) : ℝ)+1 := by
  have hf : (flipTime a).val ≤ 1/2 := by dsimp [flipTime]; linarith
  have hh := half_displacement h (reversed z) (flipTime a) hf
  simpa only [reversed_apply, flipTime_flip, flipTime_zero] using hh

theorem endpoint_displacement (h : ExitCountFiniteStatement) (z : SinglePath) :
    ‖z oneTime-z zeroTime‖ ≤ (exitCount z : ℝ)+2 := by
  have hfirst := half_displacement h z midTime (by norm_num [midTime])
  have hsecond := second_half_displacement h z midTime (by norm_num [midTime])
  calc
    _ ≤ ‖z oneTime-z midTime‖+‖z midTime-z zeroTime‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖z midTime-z oneTime‖+‖z midTime-z zeroTime‖ := by rw [norm_sub_rev]
    _ ≤ ((halfExitCount (reversed z):ℝ)+1)+((halfExitCount z:ℝ)+1) :=
      add_le_add hsecond hfirst
    _ = _ := by simp only [exitCount, Nat.cast_add]; ring

theorem endpoint_to_point (h : ExitCountFiniteStatement) (z : SinglePath) (a : Time) :
    ‖z a-z zeroTime‖ ≤ 2*(exitCount z : ℝ)+3 ∧
      ‖z a-z oneTime‖ ≤ 2*(exitCount z : ℝ)+3 := by
  have hends := endpoint_displacement h z
  have hleft : (halfExitCount z : ℝ) ≤ (exitCount z : ℝ) := by
    exact_mod_cast (Nat.le_add_right (halfExitCount z) (halfExitCount (reversed z)))
  have hright : (halfExitCount (reversed z) : ℝ) ≤ (exitCount z : ℝ) := by
    exact_mod_cast (Nat.le_add_left (halfExitCount (reversed z)) (halfExitCount z))
  by_cases ha : a.val ≤ 1/2
  · have hp := half_displacement h z a ha
    refine ⟨by linarith, ?_⟩
    have ht := norm_sub_le_norm_sub_add_norm_sub (z a) (z zeroTime) (z oneTime)
    rw [norm_sub_rev (z zeroTime) (z oneTime)] at ht
    linarith
  · have hp := second_half_displacement h z a (le_of_not_ge ha)
    refine ⟨?_, by linarith⟩
    have ht := norm_sub_le_norm_sub_add_norm_sub (z a) (z oneTime) (z zeroTime)
    linarith

def exitCenters (z : SinglePath) : Finset R3 :=
  ((Finset.range (halfExitCount z+1)).image (fun k => z (clampTime (exitTime z k)))) ∪
  ((Finset.range (halfExitCount (reversed z)+1)).image
    (fun k => reversed z (clampTime (exitTime (reversed z) k))))

theorem exitCenters_card (z : SinglePath) : (exitCenters z).card ≤ exitCount z+2 := by
  apply (Finset.card_union_le _ _).trans
  have h₁ := Finset.card_image_le (s := Finset.range (halfExitCount z+1))
    (f := fun k => z (clampTime (exitTime z k)))
  have h₂ := Finset.card_image_le (s := Finset.range (halfExitCount (reversed z)+1))
    (f := fun k => reversed z (clampTime (exitTime (reversed z) k)))
  simp only [Finset.card_range] at h₁ h₂
  unfold exitCount
  omega

theorem exitCenters_cover (h : ExitCountFiniteStatement) (z : SinglePath) (a : Time) :
    ∃ x ∈ exitCenters z, ‖z a-x‖ ≤ 1 := by
  by_cases ha : a.val ≤ 1/2
  · obtain ⟨k, hk, hka⟩ := half_cover h z a ha
    exact ⟨_, Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr (by omega), rfl⟩), hka⟩
  · have hf : (flipTime a).val ≤ 1/2 := by dsimp [flipTime]; linarith
    obtain ⟨k, hk, hka⟩ := half_cover h (reversed z) (flipTime a) hf
    refine ⟨_, Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr (by omega), rfl⟩), ?_⟩
    simpa only [reversed_apply, flipTime_flip] using hka

end SFLean.Full.W.AMM11
