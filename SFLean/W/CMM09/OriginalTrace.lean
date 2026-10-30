module

public import SFLean.Full.Contrib.CMM.Dict
public import SFLean.W.DEDUP203.HeatTrace
public import SFLean.W.DEDUP203.Partition
public import SFLean.W.AMM22.Geometry
public import SFLean.W.SDX025.KernelProductTrace

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM09

open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (Start)

/-- The linked symmetric spectrum has the native positive-time path partition. -/
theorem OriginalTraceDictionaryStatement_holds :
    SFLean.Full.Contrib.CMM.OriginalTraceDictionaryStatement := by
  intro a ha I _ K hK
  let t : ℝ := beta a.q / 2
  have ht : 0 < t := half_pos (inv_pos.mpr ha.2.1.2.2.2.2.2.1)
  have htime : 2 * t = beta a.q := by
    dsimp only [t]
    ring
  let i := originalInclusion a
  let T := i.toContinuousLinearMap.comp ((heat K t).comp i.toContinuousLinearMap.adjoint)
  let k : Start a.q.N → Start a.q.N → ℝ≥0∞ :=
    symmetricKernel a.q.geometry a.q.N (radius a.q) t
  let : SFinite a.law := SFLean.Full.W.AMM22.path_law_sfinite a
  obtain ⟨B, hB, ⟨b⟩⟩ := SFLean.Full.W.AMM22.path_l2_basis a
  let : Countable B := hB
  have hrep : RealKernelRepresents a.law T (fun X Y => (k X Y).toReal) :=
    hK.2 t ht
  have hproduct := SFLean.Full.W.SDX025.KernelProductTraceStatement_holds
    a.law inferInstance B b T T
    (fun X Y => ((k X Y).toReal : ℂ)) (fun X Y => ((k X Y).toReal : ℂ))
    hrep.1 hrep.1 hrep.2 hrep.2
  have htrace := SFLean.Full.W.DEDUP203.trace_compressed_half_heat i b K hK.1 t ht
  change trace b (T * T) = heatTrace K (2 * t) at htrace
  rw [htime] at htrace
  have hpartition :
      (∫⁻ xy : Start a.q.N × Start a.q.N, k xy.2 xy.1 * k xy.1 xy.2
        ∂a.law.prod a.law) = partition a.q := by
    have h := SFLean.Full.W.DEDUP203.half_kernel_partition a ha t ht
    rw [htime] at h
    exact h
  have hm : Measurable (fun xy : Start a.q.N × Start a.q.N =>
      k xy.2 xy.1 * k xy.1 xy.2) := by
    have hk := SFLean.Full.W.F2SAN006.measurable_symmetricKernel
      a.q.geometry a.q.N (radius a.q) t
      (SFLean.Full.W.F2SAN006.valid_region_open a ha)
    exact (hk.comp measurable_swap).mul hk
  have hfinite :
      (∫⁻ xy : Start a.q.N × Start a.q.N, k xy.2 xy.1 * k xy.1 xy.2
        ∂a.law.prod a.law) ≠ ⊤ := by
    rw [hpartition]
    exact ha.2.2.2.2.2.2.2.2.2.ne
  have hreal := integral_toReal hm.aemeasurable (ae_lt_top hm hfinite)
  calc
    heatTrace K (beta a.q) = trace b (T * T) := htrace.symm
    _ = (∫ xy : Start a.q.N × Start a.q.N,
        ((k xy.2 xy.1).toReal : ℂ) * ((k xy.1 xy.2).toReal : ℂ)
        ∂a.law.prod a.law).re := hproduct.2.2
    _ = ∫ xy : Start a.q.N × Start a.q.N,
        (k xy.2 xy.1).toReal * (k xy.1 xy.2).toReal
        ∂a.law.prod a.law := by
      have h := integral_re hproduct.1
      change (∫ xy : Start a.q.N × Start a.q.N,
        (((k xy.2 xy.1).toReal : ℂ) * ((k xy.1 xy.2).toReal : ℂ)).re
        ∂a.law.prod a.law) =
        (∫ xy : Start a.q.N × Start a.q.N,
          ((k xy.2 xy.1).toReal : ℂ) * ((k xy.1 xy.2).toReal : ℂ)
          ∂a.law.prod a.law).re at h
      rw [← h]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    _ = (∫⁻ xy : Start a.q.N × Start a.q.N, k xy.2 xy.1 * k xy.1 xy.2
        ∂a.law.prod a.law).toReal := by
      simpa only [ENNReal.toReal_mul] using hreal
    _ = a.partitionReal := by
      rw [hpartition]
      rfl

end SFLean.Full.W.CMM09
