module

public import SFLean.Full.Contrib.CC01.NCRI.Public
public import SFLean.Full.Fix2.OP.Physical
public import SFLean.Full.Fix2.OP.C2
public import SFLean.Full.Fix2.OP.PhaseSplits
public import SFLean.W.MGX031.Spectrum
public import SFLean.W.OPW010.CarrierDensity
public import SFLean.W.OPW026.GibbsMultiplier
public import SFLean.W.OPW028.StrictPositive
public import SFLean.W.OPW029.RadiusAxisNull
public import SFLean.W.OPW030.Gibbs
public import SFLean.W.OPW031.WeightedHeat
public import SFLean.W.OPW039.HeatComparison
public import SFLean.W.OPW054.Rotation
public import SFLean.W.OPW055.DominatedC2Integral
public import SFLean.W.F2OP010.TraceSupport
public import SFLean.W.F2OP010.Moments
public import SFLean.W.F2OP014.PhaseSplits
public import SFLean.W.F2OP015.LoopDisintegration
public import SFLean.W.SLW021.Normalizer
public import SFLean.W.LNX056.Radius

@[expose] public section

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.NCRI
open SFLean.Full.Operators SFLean.Full.Defs
open SFLean.Full.Fix2.OP

theorem container_spectrum : ContainerMinmaxSpectrumStatement :=
  containerMinmaxSpectrumFromV2 SFLean.Full.W.MGX031.closed_container_forms
    SFLean.Full.W.MGX031.compact_container_forms infiniteFormDimensionV2
    (fun _ => minmaxSpectrumV2)

/-- The untwisted trace supplies heat finiteness before angular comparison. -/
theorem container_heat (hDiagonal : ContainerDiagonalTraceStatementV2) :
    ContainerHeatTraceStatement := by
  have hmass := containerBoseMassIdentityFromV2 hDiagonal
    SFLean.Full.W.F2OP010.containerLoopDisintegration
  intro N hN U a hopen hb ha hne n center hn ω t ht
  obtain ⟨u, hfinite, hu⟩ := container_spectrum N hN U a hopen hb ha hne n center hn ω
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let S := max (R + ‖center‖) 0
  have hS : 0 ≤ S := le_max_right _ _
  have hUS : ∀ x ∈ U, ‖x - center‖ ≤ S := by
    intro x hx
    calc
      ‖x - center‖ ≤ ‖x‖ + ‖center‖ := norm_sub_le x center
      _ ≤ R + ‖center‖ := by linarith [hR x hx]
      _ ≤ S := le_max_left _ _
  have hq0 : (rotating n center 0 : ContainerJet N → ℝ) = kinetic := by
    funext v
    simp [rotating]
  have hfiniteHeat : ∀ s : ℝ, 0 < s →
      heatSum scalar (containerFormDomain N U a) (rotating n center ω) s ≠ ⊤ := by
    intro s hs
    let T : Temperature := ⟨(s/2)⁻¹, inv_pos.mpr (half_pos hs)⟩
    have hbase : heatSum scalar (containerFormDomain N U a) kinetic (s/2) ≠ ⊤ := by
      have hz : containerPartition N U a T n center 0 ≠ ⊤ := by
        rw [hmass N hN U a T hopen hb ha hne n center]
        exact SFLean.Full.W.SLW021.containerPartition_ne_top N unitLength a U (duration T) hb
      simpa only [containerPartition, partition, T, inv_inv, hq0] using hz
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbase)
      (SFLean.Full.W.OPW039.ContainerRotatingHeatComparisonStatement_holds
        SFLean.Full.W.OPW017.ContainerAngularBoundStatement_holds
        N U a n center S ω s hS hn hUS hs)
  obtain ⟨c, hc⟩ := closedForm_lowerBound _ _
    ((SFLean.Full.W.MGX031.closed_container_forms N U a hopen hb).2 n center hn ω).1
  have hlo : ∃ c : ℝ, ∀ k,
      c ≤ (minmax scalar (containerFormDomain N U a) (rotating n center ω) k).toReal :=
    ⟨c, eigenfamily_lowerBound _ _ _ _ u c
      ((SFLean.Full.W.MGX031.closed_container_forms N U a hopen hb).2 n center hn ω).2 hu hc⟩
  exact ⟨positiveHeat _ _ _ hfinite t, hfiniteHeat t ht,
    fun m => SFLean.Full.W.OPW031.WeightedHeatFinitenessStatement_holds
      _ _ _ hfinite hlo hfiniteHeat m t ht⟩

theorem trace_identity (hKernel : ContainerHeatKernelStatementV2)
    (hDiagonal : ContainerDiagonalTraceStatementV2) : ContainerBoseTraceIdentityStatementV2 :=
  containerBoseTraceIdentityFromV2 SFLean.Full.W.F2OP010.containerKernelFinite hKernel hDiagonal
    SFLean.Full.W.F2OP010.containerLoopDisintegration

theorem container_regularity (hKernel : ContainerHeatKernelStatementV2)
    (hDiagonal : ContainerDiagonalTraceStatementV2)
    (hRotation : ContainerRotatingDiagonalTraceStatementV2) : ContainerC2Statement :=
  containerC2FromV2 (container_heat hDiagonal) (trace_identity hKernel hDiagonal)
    SFLean.Full.W.F2OP010.ContainerRotationMomentStatementV2_holds
    (containerRotationCharacteristicFromV2
      SFLean.Full.W.F2OP014.ContainerPhaseKernelIntegrabilityStatementV2_holds hRotation
      SFLean.Full.W.F2OP015.ContainerRotatingLoopDisintegrationStatementV2_holds)
    (fun _ => SFLean.Full.W.OPW054.RotationDerivativeDominationStatement_holds)
    (fun _ => SFLean.Full.W.OPW055.DominatedC2IntegralStatement_holds)

theorem spectral_classical_inertia (hDiagonal : ContainerDiagonalTraceStatementV2) :
    SFLean.Full.Operators.ClassicalInertiaStatement :=
  classicalInertiaFromRadius (containerRadiusGibbs container_spectrum (container_heat hDiagonal)
    SFLean.Full.W.OPW030.RadiusObservableMeasurableStatement_holds
    SFLean.Full.W.OPW030.RadiusObservableBoundStatement_holds
    SFLean.Full.W.OPW029.RadiusAxisNullStatement_holds
    SFLean.Full.W.OPW010.ContainerCarrierDensityStatement_holds
    (fun _ => SFLean.Full.W.OPW026.GibbsMultiplierExpectationStatement_holds)
    (fun _ => SFLean.Full.W.OPW028.GibbsMultiplierStrictPositiveStatement_holds))

theorem physical_classical_inertia (hDiagonal : ContainerDiagonalTraceStatementV2) :
    SFLean.Full.NCRI.ClassicalInertiaStatement := by
  intro Ω N L a T hΩ hN ha hcfg n x hn
  let g : SFLean.Full.Magnetic.Gas := ⟨N, L, a, Ω, T⟩
  have hg : SFLean.Full.Magnetic.ValidGas g :=
    ⟨hN, ha, hΩ.1, hΩ.2.1, hΩ.2.2, hcfg⟩
  obtain ⟨hR, hRx⟩ := SFLean.Full.W.LNX056.RadiusStatement_holds Ω hΩ x
  obtain ⟨hpos, hbound⟩ := spectral_classical_inertia hDiagonal N hN (dilate L Ω) a T n
    (L.val • x) (SFLean.Full.W.MGX031.container_open hg)
    (SFLean.Full.W.MGX031.container_bounded hg) ha
    (SFLean.Full.W.MGX031.container_nonempty hg) hn
  refine ⟨hR, hpos, ?_⟩
  have hh := hbound (L.val * SFLean.Full.NCRI.radius Ω x) (mul_pos L.property hR).le (by
    rintro _ ⟨y, hy, rfl⟩
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos L.property]
    exact mul_le_mul_of_nonneg_left (hRx y hy) L.property.le)
  change classicalInertia N (dilate L Ω) a T n (L.val • x) ≤ _
  calc
    _ ≤ (N : ℝ) * (L.val * SFLean.Full.NCRI.radius Ω x)^2/2 := hh
    _ = _ := by ring

theorem rotating_regularity (hKernel : ContainerHeatKernelStatementV2)
    (hDiagonal : ContainerDiagonalTraceStatementV2)
    (hRotation : ContainerRotatingDiagonalTraceStatementV2) : RotatingRegularityStatement := by
  intro Ω N L a T hΩ hN ha hcfg n x hn
  let g : SFLean.Full.Magnetic.Gas := ⟨N, L, a, Ω, T⟩
  have hg : SFLean.Full.Magnetic.ValidGas g :=
    ⟨hN, ha, hΩ.1, hΩ.2.1, hΩ.2.2, hcfg⟩
  have hopen := SFLean.Full.W.MGX031.container_open hg
  have hb := SFLean.Full.W.MGX031.container_bounded hg
  have hne := SFLean.Full.W.MGX031.container_nonempty hg
  refine ⟨fun ω => ?_, container_regularity hKernel hDiagonal hRotation N hN
    (dilate L Ω) a T hopen hb ha hne n (L.val • x) hn⟩
  exact (container_heat hDiagonal N hN (dilate L Ω) a hopen hb ha hne n (L.val • x) hn ω
    T.val⁻¹ (inv_pos.mpr T.property)).imp_right (fun h => h.1)

end SFLean.Full.Contrib.CC01.NCRI
