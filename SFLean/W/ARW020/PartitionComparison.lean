module

public import SFLean.Full.Area.PartitionNodes
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.ARW020
open SFLean.Full.Area SFLean.Full.Defs.Paths

theorem eLpNorm_two_le_sqrt (f : Path → R3) (hf : MemLp f 2 wiener3)
    {b : ℝ} (hb : (∫ w, ‖f w‖^2 ∂wiener3) ≤ b) :
    eLpNorm f 2 wiener3 ≤ ENNReal.ofReal (Real.sqrt b) := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← one_div, ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hb)

def dyadicPartition (m : ℕ) : Fin (2^m+1) → Time := fun k => meshTime m k.val

theorem dyadicPartition_val (m : ℕ) (k : Fin (2^m+1)) :
    (dyadicPartition m k).val = (k.val : ℝ) / (2 : ℝ)^m := by
  dsimp [dyadicPartition, meshTime]
  apply min_eq_right
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast Nat.le_of_lt_succ k.isLt

theorem dyadicPartition_valid (m : ℕ) : validPartition (dyadicPartition m) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    simp [dyadicPartition_val, zeroTime]
  · apply Subtype.ext
    simp [dyadicPartition_val, oneTime]
  · intro i j hij
    change (dyadicPartition m i).val < (dyadicPartition m j).val
    rw [dyadicPartition_val, dyadicPartition_val]
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    exact_mod_cast hij

theorem dyadicPartition_mesh (m : ℕ) :
    partitionMesh (dyadicPartition m) = (1/2 : ℝ)^m := by
  have hd (k : Fin (2^m)) :
      (dyadicPartition m k.succ).val - (dyadicPartition m k.castSucc).val =
        (1/2 : ℝ)^m := by
    simp only [dyadicPartition_val, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
      Nat.cast_one, one_div_pow]
    ring
  unfold partitionMesh
  simp_rw [hd]
  simp

theorem eLpNorm_sub_four_le (f g h k : Path → R3) :
    eLpNorm (f-k) 2 wiener3 ≤ eLpNorm (f-g) 2 wiener3 +
      eLpNorm (g-h) 2 wiener3 + eLpNorm (h-k) 2 wiener3 := by
  have h₁ := eLpNorm_add_le (f := f-g) (g := g-k) (μ := wiener3)
    (p := 2) (by norm_num)
  have h₂ := eLpNorm_add_le (f := g-h) (g := h-k) (μ := wiener3)
    (p := 2) (by norm_num)
  rw [sub_add_sub_cancel] at h₁ h₂
  exact h₁.trans (by
    simpa only [add_assoc] using add_le_add (le_refl (eLpNorm (f-g) 2 wiener3)) h₂)

theorem partition_comparison_bound (henergy : PartitionRefinementEnergyStatement)
    (hmerge : PartitionMergeStatement) (hdyad : DyadicPolygonStatement)
    {n : ℕ} (p : Fin (n+1) → Time) (hp : validPartition p) (m : ℕ) :
    eLpNorm (fun w => partitionSum p 0 w-singleArea 0 w) 2 wiener3 ≤
      ENNReal.ofReal (Real.sqrt ((3/2 : ℝ)*partitionMesh p)) +
      ENNReal.ofReal (Real.sqrt ((3/2 : ℝ)*(1/2 : ℝ)^m)) +
      eLpNorm (fun w => singleLeftSum m 0 w-singleArea 0 w) 2 wiener3 := by
  obtain ⟨r, s, hs, hps, hqs, _⟩ :=
    hmerge n (2^m) p (dyadicPartition m) hp (dyadicPartition_valid m)
  obtain ⟨hP, hPenergy⟩ := henergy n r p s hp hs hps
  obtain ⟨hQ, hQenergy⟩ :=
    henergy (2^m) r (dyadicPartition m) s (dyadicPartition_valid m) hs hqs
  have hbP := eLpNorm_two_le_sqrt _ hP hPenergy
  have hbQ := eLpNorm_two_le_sqrt _ hQ hQenergy
  have hgrid : partitionSum (dyadicPartition m) 0 = singleLeftSum m 0 := by
    funext w
    exact (hdyad m 0 w).symm
  rw [dyadicPartition_mesh, hgrid] at hbQ
  have htriangle := eLpNorm_sub_four_le (partitionSum p 0) (partitionSum s 0)
    (singleLeftSum m 0) (singleArea 0)
  rw [eLpNorm_sub_comm (partitionSum p 0) (partitionSum s 0)] at htriangle
  exact htriangle.trans (add_le_add (add_le_add hbP hbQ) le_rfl)

theorem PartitionComparisonStatement_holds :
    SFLean.Full.Area.PartitionComparisonStatement := by
  intro henergy hmerge hwiener hdyad n p hp hmesh
  have hgeom : Tendsto (fun m : ℕ => (1/2 : ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hP : Tendsto (fun l => ENNReal.ofReal
      (Real.sqrt ((3/2 : ℝ)*partitionMesh (p l)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hmesh.const_mul (3/2 : ℝ)).sqrt
  have hQ : Tendsto (fun l => ENNReal.ofReal
      (Real.sqrt ((3/2 : ℝ)*(1/2 : ℝ)^l))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hgeom.const_mul (3/2 : ℝ)).sqrt
  have hupper := (hP.add hQ).add hwiener.2.2
  simp only [add_zero] at hupper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => bot_le) (fun l => partition_comparison_bound henergy hmerge hdyad (p l) (hp l) l)

end SFLean.Full.W.ARW020
