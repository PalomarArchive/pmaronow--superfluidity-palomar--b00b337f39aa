module

public import SFLean.Full.Fix2.OP.PathSplits
public import SFLean.Full.Defs.Paths.OAIBridge
public import Mathlib.Data.Fintype.Perm

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2OP002

theorem normalizedEuclideanBridge_probability (N : ℕ) (β : Paths.Duration)
    (X Y : Paths.Start N) :
    IsProbabilityMeasure (Paths.normalizedEuclideanBridge N β X Y) := by
  have : IsProbabilityMeasure Paths.noiseLaw := by
    unfold Paths.noiseLaw
    infer_instance
  have : IsProbabilityMeasure (Paths.independentNoise N) := by
    unfold Paths.independentNoise
    infer_instance
  unfold Paths.normalizedEuclideanBridge
  infer_instance

theorem euclideanBridge_univ (N : ℕ) (β : Paths.Duration) (X Y : Paths.Start N) :
    Paths.euclideanBridge N β X Y univ = Paths.endpointWeight N β X Y := by
  have := normalizedEuclideanBridge_probability N β X Y
  simp [Paths.euclideanBridge]

theorem endpointWeight_ne_top (N : ℕ) (β : Paths.Duration) (X Y : Paths.Start N) :
    Paths.endpointWeight N β X Y ≠ ⊤ := by
  unfold Paths.endpointWeight
  exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)

theorem euclideanBridge_apply_le (N : ℕ) (β : Paths.Duration) (X Y : Paths.Start N)
    (s : Set (Paths.ContainerPath N)) :
    Paths.euclideanBridge N β X Y s ≤ Paths.endpointWeight N β X Y := by
  rw [← euclideanBridge_univ]
  exact measure_mono (subset_univ s)

theorem euclideanBridge_apply_ne_top (N : ℕ) (β : Paths.Duration) (X Y : Paths.Start N)
    (s : Set (Paths.ContainerPath N)) : Paths.euclideanBridge N β X Y s ≠ ⊤ :=
  ne_top_of_le_ne_top (endpointWeight_ne_top N β X Y)
    (euclideanBridge_apply_le N β X Y s)

theorem ContainerKernelFiniteStatementV2_holds :
    SFLean.Full.Fix2.OP.ContainerKernelFiniteStatementV2 := by
  intro N U a β X Y
  unfold SFLean.Full.Fix2.OP.containerKernelMass
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero N)
  · exact ENNReal.sum_ne_top.mpr (fun σ _ => euclideanBridge_apply_ne_top N β _ _ _)

theorem heatDensity_le (β : Paths.Duration) (d : Paths.R3) :
    Paths.heatDensity β d ≤ Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ) := by
  unfold Paths.heatDensity
  apply mul_le_of_le_one_right
    (Real.rpow_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) β.property.le) _)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (mul_nonneg (by norm_num) β.property.le)

theorem endpointWeight_le (N : ℕ) (β : Paths.Duration) (X Y : Paths.Start N) :
    Paths.endpointWeight N β X Y ≤
      ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) ^ N := by
  unfold Paths.endpointWeight
  calc
    _ ≤ ∏ _i : Fin N, ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) :=
      Finset.prod_le_prod (fun _ _ => ENNReal.ofReal_le_ofReal (heatDensity_le β _))
    _ = _ := by simp

theorem containerKernelMass_le (N : ℕ) (U : Set R3) (a : ℝ) (β : Paths.Duration)
    (X Y : Ambient N) :
    SFLean.Full.Fix2.OP.containerKernelMass N U a β X Y ≤
      ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) ^ N := by
  classical
  let C := ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) ^ N
  have hC (σ : Equiv.Perm (Fin N)) :
      Paths.euclideanBridge N β (SFLean.Full.Fix2.OP.configurationStart X)
        (fun i => SFLean.Full.Fix2.OP.configurationStart Y (σ i))
        (Paths.containerSurvives N SFLean.Full.Fix2.OP.unitLength a U) ≤ C :=
    (euclideanBridge_apply_le N β _ _ _).trans (endpointWeight_le N β _ _)
  unfold SFLean.Full.Fix2.OP.containerKernelMass
  calc
    _ ≤ (N.factorial : ℝ≥0∞)⁻¹ * ∑ _σ : Equiv.Perm (Fin N), C :=
      mul_le_mul' le_rfl (Finset.sum_le_sum (fun σ _ => hC σ))
    _ = C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero N)
        (by simp), one_mul]

theorem euclideanBridge_endpoints (N : ℕ) (β : Paths.Duration) (X Y : Paths.Start N) :
    ∀ᵐ x ∂Paths.euclideanBridge N β X Y,
      x Paths.zeroTime = X ∧ x Paths.oneTime = Y :=
  Measure.ae_smul_measure (Paths.OAIBridge.euclidean_endpoint N β X Y).2 _

theorem euclideanBridge_survival_eq_zero_of_not_start_mem (N : ℕ) (L : Paths.Length)
    (a : ℝ) (U : Set Paths.R3) (β : Paths.Duration) (X Y : Paths.Start N)
    (hX : X ∉ Paths.containerAllowed N L a U) :
    Paths.euclideanBridge N β X Y (Paths.containerSurvives N L a U) = 0 := by
  have he := ae_iff.mp (euclideanBridge_endpoints N β X Y)
  apply measure_mono_null (t := {x | ¬(x Paths.zeroTime = X ∧ x Paths.oneTime = Y)}) _ he
  intro x hx hends
  apply hX
  rw [← hends.1]
  exact hx Paths.zeroTime

theorem configurationStart_mem (N : ℕ) (U : Set R3) (a : ℝ) (X : Ambient N) :
    SFLean.Full.Fix2.OP.configurationStart X ∈
      Paths.containerAllowed N SFLean.Full.Fix2.OP.unitLength a U ↔
    X ∈ containerAllowed N U a := by
  simp [Paths.containerAllowed, Paths.dilatedContainer, SFLean.Full.Fix2.OP.unitLength,
    SFLean.Full.Fix2.OP.configurationStart, containerAllowed, dist_eq_norm]

theorem containerKernelMass_eq_zero_of_not_mem (N : ℕ) (U : Set R3) (a : ℝ)
    (β : Paths.Duration) (X Y : Ambient N) (hX : X ∉ containerAllowed N U a) :
    SFLean.Full.Fix2.OP.containerKernelMass N U a β X Y = 0 := by
  have hstart := mt (configurationStart_mem N U a X).mp hX
  unfold SFLean.Full.Fix2.OP.containerKernelMass
  have hzero (σ : Equiv.Perm (Fin N)) :=
    euclideanBridge_survival_eq_zero_of_not_start_mem N SFLean.Full.Fix2.OP.unitLength a U β
      (SFLean.Full.Fix2.OP.configurationStart X)
      (fun i => SFLean.Full.Fix2.OP.configurationStart Y (σ i)) hstart
  simp only [hzero, Finset.sum_const_zero, mul_zero]

theorem containerAllowed_measure_lt_top (N : ℕ) (U : Set R3) (a : ℝ)
    (hb : Bornology.IsBounded U) : ambientLaw N (containerAllowed N U a) < ⊤ := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let B : Set (Direction N → ℝ) := Set.pi univ (fun _ => Icc (-R) R)
  have hbox : IsCompact ((WithLp.toLp 2) '' B : Set (Ambient N)) :=
    (isCompact_univ_pi (fun _ : Direction N => isCompact_Icc)).image
      (PiLp.continuous_toLp 2 (fun _ : Direction N => ℝ))
  have hsub : containerAllowed N U a ⊆ (WithLp.toLp 2) '' B := by
    intro X hX
    refine ⟨WithLp.ofLp X, ?_, by simp⟩
    intro p _hp
    have h := (PiLp.norm_apply_le (position X p.1) p.2).trans
      (hR (position X p.1) (hX.1 p.1))
    exact abs_le.mp (by simpa [position, Real.norm_eq_abs] using h)
  have : IsLocallyFiniteMeasure (ambientLaw N) := by
    unfold ambientLaw
    infer_instance
  exact (measure_mono hsub).trans_lt hbox.measure_lt_top

theorem containerKernelMass_diagonal_lintegral_le (N : ℕ) (U : Set R3) (a : ℝ)
    (β : Paths.Duration) :
    (∫⁻ X, SFLean.Full.Fix2.OP.containerKernelMass N U a β X X ∂ambientLaw N) ≤
      ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) ^ N *
        ambientLaw N (containerAllowed N U a) := by
  classical
  let C := ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) ^ N
  calc
    _ ≤ ∫⁻ X, (containerAllowed N U a).indicator (fun _ => C) X ∂ambientLaw N := by
      apply lintegral_mono
      intro X
      by_cases hX : X ∈ containerAllowed N U a
      · simpa only [indicator_of_mem hX] using containerKernelMass_le N U a β X X
      · simp [indicator_of_notMem hX, containerKernelMass_eq_zero_of_not_mem N U a β X X hX]
    _ ≤ C * ambientLaw N (containerAllowed N U a) := lintegral_indicator_const_le _ _

theorem containerKernelMass_diagonal_lintegral_ne_top (N : ℕ) (U : Set R3) (a : ℝ)
    (β : Paths.Duration) (hb : Bornology.IsBounded U) :
    (∫⁻ X, SFLean.Full.Fix2.OP.containerKernelMass N U a β X X ∂ambientLaw N) ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (containerAllowed_measure_lt_top N U a hb).ne)
    (containerKernelMass_diagonal_lintegral_le N U a β)

theorem containerPartition_zero (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (n center : R3) : containerPartition N U a T n center 0 =
      partition scalar (containerFormDomain N U a) kinetic T := by
  have he : rotating (N := N) n center (0 : ℝ) = kinetic := by
    funext u
    simp [rotating]
  unfold containerPartition
  rw [he]

end SFLean.Full.W.F2OP002
