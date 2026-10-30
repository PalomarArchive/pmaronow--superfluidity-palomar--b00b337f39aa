module

public import SFLean.Full.Contrib.ARM.Dict
public import SFLean.W.ARM.Dict
public import SFLean.W.CC01.OldLabel.Solution
public import SFLean.W.PATH012.Kernel
public import SFLean.W.PATH010.Representative

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM13
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ARM

theorem native_survival_preimage (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ) :
    SFLean.Full.Thermal.Slab.survival (.torus L) j r =
      SFLean.Full.Defs.Paths.projectedPath j L ⁻¹' SFLean.Full.Defs.Paths.survives j L r := by
  ext x
  simp only [SFLean.Full.Thermal.Slab.survival, SFLean.Full.Thermal.Slab.allowed,
    SFLean.Full.Thermal.Slab.physicalRegion, mem_ofPred_eq, mem_univ, implies_true,
    true_and, mem_preimage, SFLean.Full.Defs.Paths.survives, SFLean.Full.Defs.Paths.allowed,
    SFLean.Full.Thermal.Slab.distance, SFLean.Full.Defs.Paths.projectedPath]
  rfl

theorem nativeKernel_eq_bridge (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ)
    (t : SFLean.Full.Defs.Paths.Duration) (X Y : SFLean.Full.Defs.Paths.Start j) :
    SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r t.val X Y =
      SFLean.Full.Defs.Paths.torusBridge j L t X Y (SFLean.Full.Defs.Paths.survives j L r) := by
  have ht : SFLean.Full.Thermal.Slab.duration t.val = t := by
    apply Subtype.ext
    simp [SFLean.Full.Thermal.Slab.duration, t.property]
  have hm := (PATH013.DomainMeasurableStatement_holds.1 j L r).2.measurableSet
  have hp := (PATH025.continuous_projectedPath j L).measurable
  have hs : MeasurableSet (SFLean.Full.Thermal.Slab.survival (.torus L) j r) := by
    rw [native_survival_preimage]
    exact hp hm
  unfold SFLean.Full.Thermal.Slab.labelledKernel SFLean.Full.Thermal.Slab.freeBridge
    SFLean.Full.Defs.Paths.torusBridge
  rw [ht, Measure.sum_apply _ hs, Measure.sum_apply _ hm]
  apply tsum_congr
  intro k
  rw [Measure.map_apply hp hm, native_survival_preimage]

theorem zeroKernel_eq_killedKernel (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ)
    (t : SFLean.Full.Defs.Paths.Duration) (X Y : Config j) :
    (zeroKernel L).labelled r j (fun _ => 0) t.val X Y =
      (SFLean.Full.Defs.Paths.killedKernel j L r t
        (OAI.HardSphere.project j L X) (OAI.HardSphere.project j L Y)).toReal := by
  change (SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r t.val
    (toStart X) (toStart Y)).toReal = _
  rw [nativeKernel_eq_bridge]
  congr 1
  exact (PATH012.killedKernel_eq_of_representatives
    PATH010.BridgeRepresentativeStatement_holds j L r t _ _ (toStart X) (toStart Y)
      rfl rfl).symm

theorem splitKernel_product (hstart : StartLawStatement)
    (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ)
    (t : SFLean.Full.Defs.Paths.Duration) (X Y : Config j) :
    Integrable (fun Z => (zeroKernel L).labelled r j (fun _ => 0) (t.val/2) X Z *
      (zeroKernel L).labelled r j (fun _ => 0) (t.val/2) Z Y) (configLaw (.torus L) j) ∧
    splitKernel (.torus L) (zeroKernel L) r j (fun _ => 0) t.val X Y =
      (SFLean.Full.Defs.Paths.killedKernel j L r t
        (OAI.HardSphere.project j L X) (OAI.HardSphere.project j L Y)).toReal := by
  let s := SFLean.Full.Defs.Paths.halfDuration t
  let F (Z : SFLean.Full.Defs.Paths.Start j) : ℝ≥0∞ :=
    SFLean.Full.Defs.Paths.torusBridge j L s (toStart X) Z
      (SFLean.Full.Defs.Paths.survives j L r) *
    SFLean.Full.Defs.Paths.torusBridge j L s Z (toStart Y)
      (SFLean.Full.Defs.Paths.survives j L r)
  have hm : Measurable F :=
    (PATH012.measurable_torus_killed_left PATH008.EuclideanKernelMeasurableStatement_holds
      PATH013.DomainMeasurableStatement_holds j L r s (toStart X)).mul
    (PATH012.measurable_torus_killed_right PATH008.EuclideanKernelMeasurableStatement_holds
      PATH013.DomainMeasurableStatement_holds j L r s (toStart Y))
  have hto : Measurable (@toStart j) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp (measurable_pi_apply i)
  have hfinite (Z : SFLean.Full.Defs.Paths.Start j) : F Z ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · let := FOX011.torusBridge_finite j L s (toStart X) Z
      exact measure_ne_top _ _
    · let := FOX011.torusBridge_finite j L s Z (toStart Y)
      exact measure_ne_top _ _
  have hadd : SFLean.Full.Defs.Paths.addDuration s s = t := by
    apply Subtype.ext
    change t.val / 2 + t.val / 2 = t.val
    ring
  have hraw (Z : Config j) :
      (zeroKernel L).labelled r j (fun _ => 0) (t.val/2) X Z *
        (zeroKernel L).labelled r j (fun _ => 0) (t.val/2) Z Y = (F (toStart Z)).toReal := by
    change (SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r s.val
      (toStart X) (toStart Z)).toReal *
      (SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r s.val
      (toStart Z) (toStart Y)).toReal = _
    rw [nativeKernel_eq_bridge j L r s, nativeKernel_eq_bridge j L r s]
    exact (ENNReal.toReal_mul).symm
  have hlintegral : (∫⁻ Z, F (toStart Z) ∂configLaw (.torus L) j) =
      SFLean.Full.Defs.Paths.killedKernel j L r t
        (OAI.HardSphere.project j L X) (OAI.HardSphere.project j L Y) := by
    calc
      _ = ∫⁻ Z, F Z ∂SFLean.Full.Defs.Paths.startLaw j L := by
        rw [← hstart L j, lintegral_map hm hto]
      _ = _ := by
        have he := PATH012.torus_killed_split_cube
          PATH008.EuclideanKernelMeasurableStatement_holds
          NIX021.euclideanBridge_split PATH010.BridgeRepresentativeStatement_holds
          PATH013.DomainMeasurableStatement_holds j L r s s (toStart X) (toStart Y)
        rw [hadd] at he
        rw [← he]
        exact (PATH012.killedKernel_eq_of_representatives
          PATH010.BridgeRepresentativeStatement_holds j L r t _ _ (toStart X) (toStart Y)
            rfl rfl).symm
  have hi : Integrable (fun Z => (F (toStart Z)).toReal) (configLaw (.torus L) j) :=
    integrable_toReal_of_lintegral_ne_top (hm.comp hto).aemeasurable (by
      rw [hlintegral]
      exact FOX011.killedKernel_ne_top _ _ _ _ _ _)
  refine ⟨hi.congr (Eventually.of_forall fun Z => (hraw Z).symm), ?_⟩
  calc
    _ = ∫ Z, (F (toStart Z)).toReal ∂configLaw (.torus L) j :=
      integral_congr_ae (Eventually.of_forall hraw)
    _ = (∫⁻ Z, F (toStart Z) ∂configLaw (.torus L) j).toReal :=
      integral_toReal (hm.comp hto).aemeasurable
        (Eventually.of_forall fun Z => (hfinite (toStart Z)).lt_top)
    _ = _ := congrArg ENNReal.toReal hlintegral

theorem splitKernel_eq_killedKernel (hstart : StartLawStatement)
    (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ)
    (t : SFLean.Full.Defs.Paths.Duration) (X Y : Config j) :
    splitKernel (.torus L) (zeroKernel L) r j (fun _ => 0) t.val X Y =
      (SFLean.Full.Defs.Paths.killedKernel j L r t
        (OAI.HardSphere.project j L X) (OAI.HardSphere.project j L Y)).toReal :=
  (splitKernel_product hstart j L r t X Y).2

end SFLean.Full.W.ARM13
