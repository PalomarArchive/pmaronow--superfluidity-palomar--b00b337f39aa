module

public import SFLean.W.CC01.CDT.KernelIdentification
public import SFLean.Full.Fix2.OP.PathSplits

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.CDT

open SFLean.Full.Contrib.CC01.CDT

theorem spectral_row_coefficient (hfk : ContainerEigenfunctionKernelStatement)
    (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (t : ℝ) (ht : 0 < t) (j : ℕ) :
    ∀ᵐ X ∂ambientLaw N,
      inner ℂ ((row_memLp N U a hU hb t ht X).toLp (Fix2.OP.containerKernel N U a t X))
        (scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j)) =
      (Real.exp (-t * (minmax scalar (containerFormDomain N U a) kinetic j).toReal) : ℂ) *
        scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j) X := by
  filter_upwards [hfk N hN U a hU hb ha hne t ht j] with X hX
  rw [L2.inner_def]
  calc
    _ = ∫ Y, Fix2.OP.containerKernel N U a t X Y *
        scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j) Y
          ∂ambientLaw N := by
      apply integral_congr_ae
      filter_upwards [(row_memLp N U a hU hb t ht X).coeFn_toLp] with Y hY
      simp only [hY, RCLike.inner_apply, starRingEnd_apply, kernel_star]
      ring
    _ = _ := hX

theorem spectral_half_square (hfk : ContainerEigenfunctionKernelStatement)
    (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (β : Paths.Duration) :
    (∫⁻ X, ∫⁻ Y, Fix2.OP.containerKernelMass N U a (Paths.halfDuration β) X Y ^ 2
      ∂ambientLaw N ∂ambientLaw N) =
        heatSum scalar (containerFormDomain N U a) kinetic β.val := by
  let : SigmaFinite (ambientLaw N) := by unfold ambientLaw; infer_instance
  have hs := spectralJets_spec _ _ _ (minmax_exists N hN U a hU hb ha hne)
  obtain ⟨e, he⟩ := Contrib.CC01.HalfTrace.carrier_basis
    (containerSpace N U a) _ hs.2.2.1 hs.2.2.2.1
  let t := β.val / 2
  have ht : 0 < t := half_pos β.property
  have hp := Contrib.CC01.HalfTrace.kernelTrace (μ := ambientLaw N)
    (containerSpace N U a) e (Fix2.OP.containerKernel N U a t)
      (fun j => (Real.exp (-t *
        (minmax scalar (containerFormDomain N U a) kinetic j).toReal) : ℂ))
      (row_memLp N U a hU hb t ht) (row_mem_space N U a hU hb t ht)
      (fun j => by simpa only [he] using
        spectral_row_coefficient hfk N hN U a hU hb ha hne t ht j)
  calc
    _ = ∫⁻ X, ∫⁻ Y, ENNReal.ofReal (‖Fix2.OP.containerKernel N U a t X Y‖ ^ 2)
        ∂ambientLaw N ∂ambientLaw N := by
      apply lintegral_congr
      intro X
      apply lintegral_congr
      intro Y
      simp only [Fix2.OP.containerKernel, dite_eq_left ht, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (F2OP008.ContainerKernelFiniteStatementV2_holds
          N U a ⟨t, ht⟩ X Y)]
      rfl
    _ = _ := hp
    _ = _ := by
      unfold heatSum
      apply tsum_congr
      intro j
      rw [heatWeight, ite_eq_right (hs.1 j).2, ite_eq_right (hs.1 j).1]
      congr 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        pow_two, ← Real.exp_add]
      congr 1
      dsimp only [t]
      ring

theorem diagonalTrace_of_eigenfunctions (hfk : ContainerEigenfunctionKernelStatement) :
    Fix2.OP.ContainerDiagonalTraceStatementV2 := by
  intro N hN U a T hU hb ha hne n center
  simp_rw [diagonal_eq_half_square N U a hU]
  rw [spectral_half_square hfk N hN U a hU hb ha hne]
  simp only [containerPartition, partition, rotating_zero, Fix2.OP.duration]

/-- The half-time trace argument needs no mass premise. -/
theorem diagonalTrace_of_heatKernel (hfk : Fix2.OP.ContainerHeatKernelStatementV2) :
    Fix2.OP.ContainerDiagonalTraceStatementV2 :=
  diagonalTrace_of_eigenfunctions (eigenfunctions_of_heatKernel hfk)

theorem massIdentity_of_heatKernel (hfk : Fix2.OP.ContainerHeatKernelStatementV2) :
    Fix2.OP.ContainerBoseMassIdentityStatementV2 :=
  Fix2.OP.containerBoseMassIdentityFromV2 (diagonalTrace_of_heatKernel hfk)
    FOX006.ContainerLoopDisintegrationStatementV2_holds

theorem traceIdentity_of_heatKernel (hfk : Fix2.OP.ContainerHeatKernelStatementV2) :
    Fix2.OP.ContainerBoseTraceIdentityStatementV2 :=
  ⟨F2OP008.ContainerKernelFiniteStatementV2_holds, hfk, massIdentity_of_heatKernel hfk⟩

theorem massIdentity_of_eigenfunctions (hfk : ContainerEigenfunctionKernelStatement) :
    Fix2.OP.ContainerBoseMassIdentityStatementV2 :=
  massIdentity_of_heatKernel (heatKernel_of_eigenfunctions hfk)

theorem traceIdentity_of_eigenfunctions (hfk : ContainerEigenfunctionKernelStatement) :
    Fix2.OP.ContainerBoseTraceIdentityStatementV2 :=
  traceIdentity_of_heatKernel (heatKernel_of_eigenfunctions hfk)

end SFLean.Full.W.CC01.CDT
