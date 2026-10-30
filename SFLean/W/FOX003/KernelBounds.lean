module

public import SFLean.Full.Operators.Fix.PathSplits
public import SFLean.W.PATH005.Kernel
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH019.Finite
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FOX003
open SFLean.Full.Operators SFLean.Full.Operators.Fix

attribute [local irreducible] Defs.Paths.euclideanBridge Defs.Paths.normalizedEuclideanBridge

theorem configurationStart_allowed_iff (N : ℕ) (U : Set R3) (a : ℝ)
    (X : Ambient N) :
    configurationStart X ∈ Defs.Paths.containerAllowed N unitLength a U ↔
      X ∈ containerAllowed N U a := by
  simp only [Defs.Paths.containerAllowed, Defs.Paths.dilatedContainer, unitLength,
    one_smul, image_id', containerAllowed, configurationStart, dist_eq_norm,
    mem_ofPred_eq]

theorem continuous_configurationStart (N : ℕ) :
    Continuous (configurationStart (N := N)) := by
  unfold configurationStart position
  fun_prop

theorem containerKernelMass_le_free (N : ℕ) (U : Set R3) (a : ℝ)
    (β : Defs.Paths.Duration) (X Y : Ambient N) :
    containerKernelMass N U a β X Y ≤
      (N.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        Defs.Paths.endpointWeight N β (configurationStart X)
          (fun i => configurationStart Y (σ i)) := by
  unfold containerKernelMass
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro σ _
  exact (measure_mono (subset_univ _)).trans_eq
    (SFLean.Full.W.PATH019.euclidean_mass N β _ _)

theorem containerKernelMass_le_diagonal (N : ℕ) (U : Set R3) (a : ℝ)
    (β : Defs.Paths.Duration) (X Y : Ambient N) :
    containerKernelMass N U a β X Y ≤ Defs.Paths.endpointWeight N β 0 0 := by
  classical
  calc
    _ ≤ (N.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        Defs.Paths.endpointWeight N β (configurationStart X)
          (fun i => configurationStart Y (σ i)) :=
      containerKernelMass_le_free N U a β X Y
    _ ≤ (N.factorial : ℝ≥0∞)⁻¹ * ∑ _σ : Equiv.Perm (Fin N),
        Defs.Paths.endpointWeight N β 0 0 := by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro σ _
      exact SFLean.Full.W.PATH019.endpointWeight_le_diagonal N β _ _ 0
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel
        (by exact_mod_cast Nat.factorial_ne_zero N) (by simp), one_mul]

theorem containerKernelMass_ne_top (N : ℕ) (U : Set R3) (a : ℝ)
    (β : Defs.Paths.Duration) (X Y : Ambient N) :
    containerKernelMass N U a β X Y ≠ ⊤ :=
  ne_top_of_le_ne_top (SFLean.Full.W.PATH019.endpointWeight_ne_top N β 0 0)
    (containerKernelMass_le_diagonal N U a β X Y)

theorem containerKernelFinite : ContainerKernelFiniteStatementV2 :=
  containerKernelMass_ne_top

theorem containerKernelMass_measurable (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (β : Defs.Paths.Duration) :
    Measurable (fun p : Ambient N × Ambient N =>
      containerKernelMass N U a β p.1 p.2) := by
  have hs := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2
    N unitLength a U hU).2.measurableSet
  have hterm (σ : Equiv.Perm (Fin N)) : Measurable
      (fun p : Ambient N × Ambient N =>
        Defs.Paths.euclideanBridge N β (configurationStart p.1)
          (fun i => configurationStart p.2 (σ i))
          (Defs.Paths.containerSurvives N unitLength a U)) := by
    have hm : Measurable (fun p : Ambient N × Ambient N =>
        (configurationStart p.1, fun i => configurationStart p.2 (σ i))) :=
      ((continuous_configurationStart N).measurable.comp measurable_fst).prodMk
        (Measurable.of_eval fun i =>
          (measurable_pi_apply (σ i)).comp
            ((continuous_configurationStart N).measurable.comp measurable_snd))
    exact ((Measure.measurable_coe hs).comp
      (SFLean.Full.W.PATH005.measurable_euclidean_bridge N β)).comp hm
  exact (Finset.measurable_sum _ (fun σ _ => hterm σ)).const_mul _

theorem containerKernelMass_zero_left (N : ℕ) (U : Set R3) (a : ℝ)
    (β : Defs.Paths.Duration) (X Y : Ambient N) (hX : X ∉ containerAllowed N U a) :
    containerKernelMass N U a β X Y = 0 := by
  classical
  unfold containerKernelMass
  suffices ∀ σ : Equiv.Perm (Fin N),
      Defs.Paths.euclideanBridge N β (configurationStart X)
        (fun i => configurationStart Y (σ i))
        (Defs.Paths.containerSurvives N unitLength a U) = 0 by
    simp only [this, Finset.sum_const_zero, mul_zero]
  intro σ
  have he := (Defs.Paths.OAIBridge.euclidean_endpoint N β (configurationStart X)
    (fun i => configurationStart Y (σ i))).2
  have hz : Defs.Paths.normalizedEuclideanBridge N β (configurationStart X)
      (fun i => configurationStart Y (σ i))
      {x | x Defs.Paths.zeroTime ≠ configurationStart X} = 0 :=
    ae_iff.1 (he.mono fun x hx => hx.1)
  have hsub : Defs.Paths.containerSurvives N unitLength a U ⊆
      {x | x Defs.Paths.zeroTime ≠ configurationStart X} := by
    intro x hx heq
    apply hX
    apply (configurationStart_allowed_iff N U a X).mp
    simpa only [heq] using hx Defs.Paths.zeroTime
  have hzero := measure_mono_null hsub hz
  simp only [Defs.Paths.euclideanBridge, Measure.smul_apply, hzero, smul_zero]

theorem containerPartition_zero_rotation (N : ℕ) (U : Set R3) (a : ℝ)
    (T : Temperature) (n center : R3) :
    containerPartition N U a T n center 0 =
      partition scalar (containerFormDomain N U a) kinetic T := by
  have hq : rotating n center 0 = (kinetic : ContainerJet N → ℝ) := by
    funext u
    simp [rotating]
  simp only [containerPartition, hq]

end SFLean.Full.W.FOX003
