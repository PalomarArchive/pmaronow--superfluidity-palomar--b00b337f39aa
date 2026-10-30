module

public import SFLean.Full.Contrib.CRM.Kernel
public import SFLean.W.F2SAN006.Kernels

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CRM09
open SFLean.Full.Contrib SFLean.Full.Contrib.CRM SFLean.Full.Thermal.Energy

theorem toStart_measurable (j : ℕ) : Measurable (ARM.toStart (j := j)) := by
  unfold ARM.toStart
  fun_prop

theorem pathRegion_open (U : Set Point) (hU : geometryValid (.container U)) :
    IsOpen (SFLean.Full.Thermal.Slab.physicalRegion (pathGeometry (.container U))) := by
  exact hU.1.1.preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous

theorem splitKernel_integrable (hb : NativeKernelBoundsStatement)
    (hc : ConfigurationLawStatement) (U : Set Point) (hU : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (t : ℝ) (hr : 0 < r) (ht : 0 < t) (X Y : Config j) :
    Integrable (fun Z =>
      (zeroKernel (.container U)).labelled r j (fun _ => 0) (t / 2) X Z *
      (zeroKernel (.container U)).labelled r j (fun _ => 0) (t / 2) Z Y)
        (configLaw (.container U) j) ∧
    splitKernel (.container U) (zeroKernel (.container U)) r j (fun _ => 0) t X Y =
      (SFLean.Full.Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r t
        (ARM.toStart X) (ARM.toStart Y)).toReal := by
  let F (Z : SFLean.Full.Defs.Paths.Start j) : ℝ≥0∞ :=
    SFLean.Full.Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r (t / 2)
      (ARM.toStart X) Z *
    SFLean.Full.Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r (t / 2)
      Z (ARM.toStart Y)
  have hm := F2SAN006.measurable_labelledKernel (pathGeometry (.container U)) j r
    (t / 2) (pathRegion_open U hU)
  have hF : Measurable F := hm.of_uncurry_left.mul hm.of_uncurry_right
  have hmap : (∫⁻ Z, F (ARM.toStart Z) ∂configLaw (.container U) j) =
      SFLean.Full.Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r t
        (ARM.toStart X) (ARM.toStart Y) := by
    rw [← lintegral_map hF (toStart_measurable j), hc U j]
    simpa only [F, add_halves] using
      F2SAN006.labelled_split (pathGeometry (.container U)) j r (t / 2) (t / 2)
        (pathRegion_open U hU) (half_pos ht) (half_pos ht)
        (ARM.toStart X) (ARM.toStart Y)
  have hfinite : (∫⁻ Z, F (ARM.toStart Z) ∂configLaw (.container U) j) ≠ ⊤ := by
    rw [hmap]
    exact (hb U hU r j t hr ht).1 X Y
  have hpoint (Z : Config j) : F (ARM.toStart Z) ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact (hb U hU r j (t / 2) hr (half_pos ht)).1 X Z
    · exact (hb U hU r j (t / 2) hr (half_pos ht)).1 Z Y
  have hi : Integrable (fun Z => (F (ARM.toStart Z)).toReal)
      (configLaw (.container U) j) :=
    integrable_toReal_of_lintegral_ne_top
      (hF.comp (toStart_measurable j)).aemeasurable hfinite
  have hraw (Z : Config j) :
      (zeroKernel (.container U)).labelled r j (fun _ => 0) (t / 2) X Z *
      (zeroKernel (.container U)).labelled r j (fun _ => 0) (t / 2) Z Y =
        (F (ARM.toStart Z)).toReal := ENNReal.toReal_mul.symm
  refine ⟨hi.congr (ae_of_all _ fun Z => (hraw Z).symm), ?_⟩
  calc
    _ = ∫ Z, (F (ARM.toStart Z)).toReal ∂configLaw (.container U) j :=
      integral_congr_ae (ae_of_all _ hraw)
    _ = (∫⁻ Z, F (ARM.toStart Z) ∂configLaw (.container U) j).toReal :=
      integral_toReal (hF.comp (toStart_measurable j)).aemeasurable
        (ae_of_all _ fun Z => (hpoint Z).lt_top)
    _ = _ := congrArg ENNReal.toReal hmap

theorem splitKernel_ofReal (hb : NativeKernelBoundsStatement)
    (hc : ConfigurationLawStatement) (U : Set Point) (hU : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (t : ℝ) (hr : 0 < r) (ht : 0 < t) (X Y : Config j) :
    ENNReal.ofReal
      (splitKernel (.container U) (zeroKernel (.container U)) r j (fun _ => 0) t X Y) =
        SFLean.Full.Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r t
          (ARM.toStart X) (ARM.toStart Y) := by
  rw [(splitKernel_integrable hb hc U hU r j t hr ht X Y).2,
    ENNReal.ofReal_toReal ((hb U hU r j t hr ht).1 X Y)]

end SFLean.Full.W.CRM09
