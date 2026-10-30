module

public import SFLean.W.F2OP008.Geometry
public import SFLean.W.PATH005.Kernel
public import SFLean.W.PATH013.Domains

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
open SFLean.Full.Operators SFLean.Full.Fix2.OP SFLean.Full.Defs

namespace SFLean.Full.W.F2OP008

theorem containerKernelMass_le (N : ℕ) (U : Set R3) (a : ℝ) (β : Paths.Duration)
    (X Y : Ambient N) :
    containerKernelMass N U a β X Y ≤ Paths.endpointWeight N β 0 0 := by
  calc
    _ ≤ (N.factorial : ℝ≥0∞)⁻¹ *
        ∑ _ : Equiv.Perm (Fin N), Paths.endpointWeight N β 0 0 := by
      apply mul_le_mul' le_rfl
      exact Finset.sum_le_sum fun σ _ =>
        SFLean.Full.W.PATH005.euclidean_bridge_le N β _ _ _
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_perm, Fintype.card_fin]
      rw [← mul_assoc, ENNReal.inv_mul_cancel
        (by exact_mod_cast Nat.factorial_ne_zero N) (by simp), one_mul]

theorem ContainerKernelFiniteStatementV2_holds : ContainerKernelFiniteStatementV2 := by
  intro N U a β X Y
  exact ne_top_of_le_ne_top (SFLean.Full.W.PATH005.endpoint_weight_ne_top N β 0 0)
    (containerKernelMass_le N U a β X Y)

theorem measurable_containerKernelMass (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (β : Paths.Duration) :
    Measurable (fun z : Ambient N × Ambient N => containerKernelMass N U a β z.1 z.2) := by
  have hs := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2
    N unitLength a U hU).2.measurableSet
  unfold containerKernelMass
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro σ hσ
  have hc : Measurable (fun z : Ambient N × Ambient N =>
      (configurationStart z.1, fun i => configurationStart z.2 (σ i))) :=
    ((continuous_configurationStart N).measurable.comp measurable_fst).prodMk
      (Measurable.of_eval fun i => ((measurable_pi_apply (σ i)).comp
        (continuous_configurationStart N).measurable).comp measurable_snd)
  simpa only [Function.comp_def] using ((Measure.measurable_coe hs).comp
    (SFLean.Full.W.PATH005.measurable_euclidean_bridge N β)).comp hc

theorem measurable_containerKernel (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (t : ℝ) :
    Measurable (fun z : Ambient N × Ambient N => containerKernel N U a t z.1 z.2) := by
  by_cases ht : 0 < t
  · simpa only [containerKernel, dite_eq_left ht, Function.comp_def] using
      Complex.measurable_ofReal.comp (measurable_containerKernelMass N U a hU ⟨t, ht⟩).ennreal_toReal
  · simpa only [containerKernel, dite_eq_right ht] using
      (measurable_const : Measurable (fun _ : Ambient N × Ambient N => (0 : ℂ)))

theorem norm_containerKernel_le (N : ℕ) (U : Set R3) (a : ℝ) (t : ℝ)
    (ht : 0 < t) (X Y : Ambient N) :
    ‖containerKernel N U a t X Y‖ ≤ (Paths.endpointWeight N ⟨t, ht⟩ 0 0).toReal := by
  simp only [containerKernel, dite_eq_left ht, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono (SFLean.Full.W.PATH005.endpoint_weight_ne_top N ⟨t, ht⟩ 0 0)
    (containerKernelMass_le N U a ⟨t, ht⟩ X Y)

end SFLean.Full.W.F2OP008
