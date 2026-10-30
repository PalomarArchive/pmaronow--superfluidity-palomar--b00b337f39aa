module

public import SFLean.W.DEDUP203.HeatTrace
public import SFLean.W.DEDUP203.Partition
public import SFLean.W.AMM22.Geometry
public import SFLean.W.SDX025.KernelProductTrace
public import SFLean.Full.Contrib.AMM.Dict

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.DEDUP203

open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (Start)

theorem OriginalTraceDictionaryStatement_holds :
    SFLean.Full.Contrib.AMM.OriginalTraceDictionaryStatement := by
  intro _hTR a ha I _ K hK
  have hP := ha.2.2
  let t : ℝ := beta (SFLean.Full.Contrib.SUPT.native a.q) / 2
  have ht : 0 < t := half_pos (inv_pos.mpr a.q.T.property)
  have htime : 2 * t = beta (SFLean.Full.Contrib.SUPT.native a.q) := by
    dsimp only [t]
    ring
  let i := originalInclusion a
  let T := i.toContinuousLinearMap.comp ((heat K t).comp i.toContinuousLinearMap.adjoint)
  let k : Start a.q.N → Start a.q.N → ℝ≥0∞ :=
    symmetricKernel (SFLean.Full.Contrib.SUPT.native a.q).geometry a.q.N
      (radius (SFLean.Full.Contrib.SUPT.native a.q)) t
  let : SFinite a.pathJob.law := SFLean.Full.W.AMM22.path_law_sfinite a.pathJob
  obtain ⟨B, hB, ⟨b⟩⟩ := SFLean.Full.W.AMM22.path_l2_basis a.pathJob
  let : Countable B := hB
  have hrep : RealKernelRepresents a.pathJob.law T (fun X Y => (k X Y).toReal) :=
    hK.2 t ht
  have hproduct := SFLean.Full.W.SDX025.KernelProductTraceStatement_holds
    a.pathJob.law inferInstance B b T T
    (fun X Y => ((k X Y).toReal : ℂ)) (fun X Y => ((k X Y).toReal : ℂ))
    hrep.1 hrep.1 hrep.2 hrep.2
  have htrace := trace_compressed_half_heat i b K hK.1 t ht
  change trace b (T * T) = heatTrace K (2 * t) at htrace
  rw [htime] at htrace
  have hpartition :
      (∫⁻ xy : Start a.q.N × Start a.q.N, k xy.2 xy.1 * k xy.1 xy.2
        ∂a.pathJob.law.prod a.pathJob.law) =
      partition (SFLean.Full.Contrib.SUPT.native a.q) := by
    have h := half_kernel_partition a.pathJob hP t ht
    rw [htime] at h
    exact h
  have hm : Measurable (fun xy : Start a.q.N × Start a.q.N =>
      k xy.2 xy.1 * k xy.1 xy.2) := by
    have hk := SFLean.Full.W.F2SAN006.measurable_symmetricKernel
      a.pathJob.q.geometry a.pathJob.q.N (radius a.pathJob.q) t
      (SFLean.Full.W.F2SAN006.valid_region_open a.pathJob hP)
    exact (hk.comp measurable_swap).mul hk
  have hfinite :
      (∫⁻ xy : Start a.q.N × Start a.q.N, k xy.2 xy.1 * k xy.1 xy.2
        ∂a.pathJob.law.prod a.pathJob.law) ≠ ⊤ := by
    rw [hpartition]
    exact hP.2.2.2.2.2.2.2.2.2.ne
  have hreal := integral_toReal hm.aemeasurable (ae_lt_top hm hfinite)
  calc
    heatTrace K (beta (SFLean.Full.Contrib.SUPT.native a.q)) =
        trace b (T * T) := htrace.symm
    _ = (∫ xy : Start a.q.N × Start a.q.N,
        ((k xy.2 xy.1).toReal : ℂ) * ((k xy.1 xy.2).toReal : ℂ)
        ∂a.pathJob.law.prod a.pathJob.law).re := hproduct.2.2
    _ = ∫ xy : Start a.q.N × Start a.q.N,
        (k xy.2 xy.1).toReal * (k xy.1 xy.2).toReal
        ∂a.pathJob.law.prod a.pathJob.law := by
      have h := integral_re hproduct.1
      change (∫ xy : Start a.q.N × Start a.q.N,
        (((k xy.2 xy.1).toReal : ℂ) * ((k xy.1 xy.2).toReal : ℂ)).re
        ∂a.pathJob.law.prod a.pathJob.law) =
        (∫ xy : Start a.q.N × Start a.q.N,
          ((k xy.2 xy.1).toReal : ℂ) * ((k xy.1 xy.2).toReal : ℂ)
          ∂a.pathJob.law.prod a.pathJob.law).re at h
      rw [← h]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    _ = (∫⁻ xy : Start a.q.N × Start a.q.N, k xy.2 xy.1 * k xy.1 xy.2
        ∂a.pathJob.law.prod a.pathJob.law).toReal := by
      simpa only [ENNReal.toReal_mul] using hreal
    _ = a.pathJob.partitionReal := by
      rw [hpartition]
      rfl

end SFLean.Full.W.DEDUP203
