module

public import SFLean.Full.NCRI.RescalingNodes
public import SFLean.Proofs.Skeleton.Q6a_Estimates
public import SFLean.Proofs.Skeleton.FinalPower

@[expose] public section

/-! Reused scalar arithmetic and proved configuration transport. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

theorem physical_power : PhysicalPowerStatement := by
  intro s a ρ D c hα ha hρ hD hDD hc
  exact SFLean.Skeleton.q6a_physical_power SFLean.Skeleton.node_final_power hα ha hρ hD hDD hc

theorem physical_normalization : PhysicalNormalizationStatement := by
  intro c D u T L K ρ hu hT hD hDeq hLeq
  have h := SFLean.Skeleton.q6a_scaled_normalization (c := c) hu hT hD hDeq hLeq
  convert h using 1 <;> simp only [one_div] <;> ring

theorem configuration_scale_forward (Ω : Set R3) (N : ℕ) (L : Length) (a u : ℝ)
    (hu : 0 < u) (hcfg : (configuration Ω N L a).Nonempty) :
    (configuration Ω N (scaleLength u hu L) (a/u)).Nonempty := by
  obtain ⟨X, hX, hpair⟩ := hcfg
  refine ⟨fun i => u⁻¹ • X i, ?_, ?_⟩
  · intro i
    obtain ⟨y, hy, hxy⟩ := hX i
    refine ⟨y, hy, ?_⟩
    dsimp [scaleLength]
    rw [← hxy, smul_smul]
    congr 1
    ring
  · intro i j hij
    have he : ‖u⁻¹ • X i-u⁻¹ • X j‖ = ‖X i-X j‖/u := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu)]
      ring
    rw [he]
    exact div_lt_div_of_pos_right (hpair i j hij) hu

theorem configuration_dilation : ConfigurationDilationStatement := by
  intro Ω N L a u hu
  refine ⟨configuration_scale_forward Ω N L a u hu, ?_⟩
  intro hcfg
  have h := configuration_scale_forward Ω N (scaleLength u hu L) (a/u) u⁻¹ (inv_pos.mpr hu) hcfg
  have hL : scaleLength u⁻¹ (inv_pos.mpr hu) (scaleLength u hu L) = L := by
    apply Subtype.ext
    dsimp [scaleLength]
    field_simp
  have ha : a/u/u⁻¹ = a := by field_simp
  simpa only [hL, ha] using h

theorem rotated_configuration : RotatedConfigurationStatement := by
  intro Ω N L a Q hcfg
  obtain ⟨X, hX, hpair⟩ := hcfg
  refine ⟨fun i => Q (X i), ?_, ?_⟩
  · intro i
    obtain ⟨y, hy, hxy⟩ := hX i
    refine ⟨Q y, ⟨y, hy, rfl⟩, ?_⟩
    change L.val • Q y = Q (X i)
    rw [← hxy]
    exact (Q.map_smul L.val y).symm
  · intro i j hij
    rw [← Q.map_sub, Q.norm_map]
    exact hpair i j hij

theorem ball_rotation : BallRotationStatement := by
  intro Ω x R Q hball y hy
  refine ⟨Q.symm y, hball ?_, by simp⟩
  rw [Metric.mem_closedBall]
  have he : dist (Q.symm y) x = dist y (Q x) := by
    simpa using Q.symm.isometry.dist_eq y (Q x)
  rw [he]
  exact Metric.mem_closedBall.mp hy

end SFLean.Full.NCRI
