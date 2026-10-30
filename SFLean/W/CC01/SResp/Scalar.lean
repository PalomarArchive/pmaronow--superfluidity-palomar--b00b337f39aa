module

public import SFLean.W.CC01.SResp.IntegralJets
public import SFLean.W.CC01.SResp.Marginal
public import SFLean.Full.Contrib.CC01.NCRI.Response
public import SFLean.W.LNX003.Container

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.SResp
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Magnetic hiding R3

theorem normalized_law (hDiagonal : Fix2.OP.ContainerDiagonalTraceStatementV2)
    (g : Gas) (hg : ValidGas g) (n center : R3) :
    gasLaw g = (containerPartition g.N (container g) g.exclusion g.temperature n center 0)⁻¹ •
      Fix2.OP.containerLoopLaw g.N (container g) g.exclusion g.temperature := by
  have h := Fix2.OP.containerBoseMassIdentityFromV2 hDiagonal
    F2OP010.containerLoopDisintegration g.N (by have := hg.1; omega)
    (container g) g.exclusion g.temperature (MGX031.container_open hg)
    (MGX031.container_bounded hg) hg.2.1 (MGX031.container_nonempty hg) n center
  rw [raw_law_eq] at h ⊢
  rw [h]
  rfl

theorem variance_center (g : Gas) (hg : ValidGas g) (n center : R3) :
    ProbabilityTheory.variance (Fix2.OP.projectedArea g.N n center) (gasLaw g) =
      SFLean.Full.NCRI.directionalVariance g.shape g.N g.L g.exclusion g.temperature n := by
  obtain ⟨hz, hf⟩ := LNX003.container_mass_bounds g.shape g.N g.L g.exclusion g.temperature
    ⟨hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1⟩ hg.1 hg.2.1 hg.2.2.2.2.2
  have ha := PATH006.ContainerAreaStatement_holds LNX003.area_borel LNX003.area_midpoint
    LNX003.area_increment LNX003.area_increment_bound LNX003.area_convergence
    LNX003.area_endpoint_bound g.N g.L g.exclusion g.shape (beta g) center
    hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2 hz hf
  apply ProbabilityTheory.variance_congr
  filter_upwards [ha.2.2] with s hs
  exact congrArg (fun v : R3 => inner ℝ n v) (hs 0)

theorem scalar_deficit (hKernel : Fix2.OP.ContainerHeatKernelStatementV2)
    (hDiagonal : Fix2.OP.ContainerDiagonalTraceStatementV2)
    (hRotation : Fix2.OP.ContainerRotatingDiagonalTraceStatementV2)
    (g : Gas) (hg : ValidGas g) (n center : R3) (hn : ‖n‖ = 1) :
    classicalInertia g.N (container g) g.exclusion g.temperature n center -
      inertia g.N (container g) g.exclusion g.temperature n center =
      g.temperature.val * SFLean.Full.NCRI.directionalVariance g.shape g.N g.L
        g.exclusion g.temperature n := by
  let μ := Fix2.OP.containerLoopLaw g.N (container g) g.exclusion g.temperature
  let A := Fix2.OP.projectedArea g.N n center
  let R := Fix2.OP.radiusTime g.N g.temperature n center
  let Z := fun ω => containerPartition g.N (container g) g.exclusion g.temperature n center ω
  have hN : 0 < g.N := by have := hg.1; omega
  have hheat := Contrib.CC01.NCRI.container_heat hDiagonal
  have hmass := (Contrib.CC01.NCRI.trace_identity hKernel hDiagonal).2.2
  have hZ (ω : ℝ) : Z ω ≠ 0 ∧ Z ω ≠ ⊤ := by
    have h := hheat g.N hN (container g) g.exclusion (MGX031.container_open hg)
      (MGX031.container_bounded hg) hg.2.1 (MGX031.container_nonempty hg)
      n center hn ω g.temperature.val⁻¹ (inv_pos.mpr g.temperature.property)
    exact ⟨ne_of_gt h.1, h.2.1⟩
  have hμ : μ univ ≠ ⊤ := by
    rw [← hmass g.N hN (container g) g.exclusion g.temperature
      (MGX031.container_open hg) (MGX031.container_bounded hg) hg.2.1
      (MGX031.container_nonempty hg) n center]
    exact (hZ 0).2
  let : IsFiniteMeasure μ := ⟨hμ.lt_top⟩
  obtain ⟨hA, hRm, C, hC, hRb⟩ := F2OP010.ContainerRotationMomentStatementV2_holds
    g.N hN (container g) g.exclusion g.temperature (MGX031.container_open hg)
    (MGX031.container_bounded hg) hg.2.1 (MGX031.container_nonempty hg) n center hn
  have htrace := Fix2.OP.containerRotationCharacteristicFromV2
    F2OP014.ContainerPhaseKernelIntegrabilityStatementV2_holds hRotation
    F2OP015.ContainerRotatingLoopDisintegrationStatementV2_holds hheat hmass
    F2OP010.ContainerRotationMomentStatementV2_holds g.N hN (container g) g.exclusion
    g.temperature (MGX031.container_open hg) (MGX031.container_bounded hg) hg.2.1
    (MGX031.container_nonempty hg) n center hn
  obtain ⟨hmean, hcurv⟩ := scalar_log_curvature g.temperature.val hA hRm
    ⟨C, hC, hRb⟩ (fun ω => (Z ω).toReal)
    (fun ω => ENNReal.toReal_pos (hZ ω).1 (hZ ω).2) (fun ω => (htrace ω).2)
  have hν := normalized_law hDiagonal g hg n center
  have hνmean : (∫ s, A s ∂gasLaw g) = 0 := by
    rw [hν, integral_smul_measure]
    change ((Z 0)⁻¹).toReal • (∫ s, A s ∂μ) = 0
    rw [hmean, smul_zero]
  have hνA : MemLp A 2 (gasLaw g) := by
    rw [hν]
    exact hA.smul_measure (ENNReal.inv_ne_top.mpr (hZ 0).1)
  have hvar : SFLean.Full.NCRI.directionalVariance g.shape g.N g.L g.exclusion
      g.temperature n = (Z 0).toReal⁻¹ * ∫ s, A s ^ 2 ∂μ := by
    rw [← variance_center g hg n center,
      ProbabilityTheory.variance_of_integral_eq_zero hνA.aemeasurable hνmean,
      hν, integral_smul_measure, ENNReal.toReal_inv]
    rfl
  have hRi : Integrable R μ := by
    apply (integrable_const C).mono' hRm.aestronglyMeasurable
    filter_upwards [hRb] with s hs
    simpa only [Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
  have hRmean : (Z 0).toReal⁻¹ * ∫ s, R s ∂μ =
      2 * g.temperature.val⁻¹ * classicalInertia g.N (container g) g.exclusion
        g.temperature n center := by
    have h := (integrated_radius hKernel hDiagonal g hg n center hn).2
    rw [hν, integral_smul_measure, ENNReal.toReal_inv] at h
    exact h
  have hfree : rotatingFreeEnergy g.N (container g) g.exclusion g.temperature n center =
      fun ω => -g.temperature.val * Real.log (Z ω).toReal := by
    funext ω
    exact ite_eq_left (hZ ω)
  rw [integral_sub hA.integrable_sq (hRi.div_const 2), integral_div] at hcurv
  change classicalInertia _ _ _ _ _ _ - (-deriv (deriv
    (rotatingFreeEnergy g.N (container g) g.exclusion g.temperature n center)) 0) = _
  rw [hfree, hcurv, hvar]
  have hT : g.temperature.val ≠ 0 := g.temperature.property.ne'
  have hRmean' : g.temperature.val * ((Z 0).toReal⁻¹ * ∫ s, R s ∂μ) =
      2 * classicalInertia g.N (container g) g.exclusion g.temperature n center := by
    rw [hRmean]
    field_simp
  dsimp only [A, R, μ] at hRmean' ⊢
  simp only [div_eq_mul_inv] at hRmean' ⊢
  linear_combination -hRmean' / 2

end SFLean.Full.W.CC01.SResp

namespace SFLean.Full.W.CC01

theorem ScalarResponseFromTraceStatement_holds :
    SFLean.Full.Contrib.CC01.NCRI.ScalarResponseFromTraceStatement := by
  intro hKernel hDiagonal hRotation Ω N L a T hΩ hN ha hcfg n x hn
  let g : SFLean.Full.Magnetic.Gas := ⟨N, L, a, Ω, T⟩
  have hg : SFLean.Full.Magnetic.ValidGas g :=
    ⟨hN, ha, hΩ.1, hΩ.2.1, hΩ.2.2, hcfg⟩
  exact SResp.scalar_deficit hKernel hDiagonal hRotation g hg n (L.val • x) hn

end SFLean.Full.W.CC01
