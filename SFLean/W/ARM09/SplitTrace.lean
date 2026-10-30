module

public import SFLean.Full.Contrib.ARM.Dict
public import SFLean.W.F2SAN006.Support
public import SFLean.W.FOX002.TorusDiagonal
public import SFLean.W.THW018.TorusBasic
public import SFLean.W.OPW009.Measure

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM09
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.ARM

attribute [local irreducible] SFLean.Full.Thermal.Slab.labelledKernel
  SFLean.Full.Defs.Paths.symmetrizedKernel

theorem toStart_measurable (j : ℕ) : Measurable (toStart (j := j)) := by
  unfold toStart
  fun_prop

theorem splitKernel_ofReal (hb : NativeKernelBoundsStatement) (hs : StartLawStatement)
    (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ) (t : ℝ) (hr : 0 < r) (ht : 0 < t)
    (X Y : Config j) :
    ENNReal.ofReal (splitKernel (.torus L) (zeroKernel L) r j (fun _ => 0) t X Y) =
      SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r t (toStart X) (toStart Y) := by
  let := THW018.torusConfig_finite L j
  have hh : 0 < t / 2 := half_pos ht
  obtain ⟨hf, hm, B, hB0, hB⟩ := hb L r j (t / 2) hr hh
  have hn (U V : Config j) : 0 ≤ (zeroKernel L).labelled r j (fun _ => 0) (t / 2) U V :=
    ENNReal.toReal_nonneg
  have hi : Integrable (fun Z => (zeroKernel L).labelled r j (fun _ => 0) (t / 2) X Z *
      (zeroKernel L).labelled r j (fun _ => 0) (t / 2) Z Y) (configLaw (.torus L) j) := by
    apply (integrable_const (B * B)).mono'
      (hm.of_uncurry_left.mul hm.of_uncurry_right).aestronglyMeasurable
    exact ae_of_all _ fun Z => by
      change ‖(zeroKernel L).labelled r j (fun _ => 0) (t / 2) X Z *
        (zeroKernel L).labelled r j (fun _ => 0) (t / 2) Z Y‖ ≤ B * B
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn X Z) (hn Z Y))]
      exact mul_le_mul (hB X Z) (hB Z Y) (hn Z Y) hB0
  rw [splitKernel, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun Z => mul_nonneg (hn X Z) (hn Z Y))]
  simp_rw [ENNReal.ofReal_mul (hn X _), zeroKernel, ENNReal.ofReal_toReal (hf _ _)]
  have hm' := F2SAN006.measurable_labelledKernel (.torus L) j r (t / 2) isOpen_univ
  have hprod : Measurable (fun Z : SFLean.Full.Defs.Paths.Start j =>
      SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r (t / 2) (toStart X) Z *
        SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r (t / 2) Z (toStart Y)) :=
    hm'.of_uncurry_left.mul hm'.of_uncurry_right
  rw [← lintegral_map hprod (toStart_measurable j), hs L j]
  have he := F2SAN006.labelled_split (.torus L) j r (t / 2) (t / 2) isOpen_univ
    hh hh (toStart X) (toStart Y)
  simpa only [SFLean.Full.Thermal.Slab.positionLaw, add_halves] using he

set_option maxHeartbeats 300000 in
theorem fullTrace_eq_diagonal (hb : NativeKernelBoundsStatement) (hs : StartLawStatement)
    (q : SFLean.Full.Contrib.SUPT.Job) (hp : parametersValid (energyParameters q)) (j : ℕ) :
    fullTrace q j = ∫⁻ X, SFLean.Full.Defs.Paths.symmetrizedKernel j
      (SFLean.Full.Contrib.SUPT.length q) (radius (energyParameters q))
      (SFLean.Full.Thermal.Slab.duration q.T.val⁻¹) X X
      ∂SFLean.Full.Operators.torusLaw j (SFLean.Full.Contrib.SUPT.length q) := by
  have hr : 0 < radius (energyParameters q) := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < q.T.val⁻¹ := inv_pos.mpr hp.2.2.2.1
  let L := SFLean.Full.Contrib.SUPT.length q
  let r := radius (energyParameters q)
  let t := q.T.val⁻¹
  have hm := F2SAN006.measurable_labelledKernel (.torus L) j r t isOpen_univ
  have hterm (π : Equiv.Perm (Fin j)) : Measurable (fun X : Config j =>
      SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r t
        (toStart X) (toStart (fun i => X (π i)))) := by
    have hperm : Measurable (fun X : Config j => fun i => X (π i)) :=
      Measurable.of_eval fun i => measurable_pi_apply (π i)
    have hpair : Measurable (fun X : Config j =>
        (toStart X, toStart (fun i => X (π i)))) :=
      (toStart_measurable j).prodMk ((toStart_measurable j).comp hperm)
    exact hm.comp (f := fun X : Config j =>
      (toStart X, toStart (fun i => X (π i)))) hpair
  have hc : ENNReal.ofReal ((j.factorial : ℝ)⁻¹) = (j.factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  unfold fullTrace
  simp_rw [splitKernel_ofReal hb hs _ _ _ _ hr ht]
  rw [← lintegral_finsetSum _ (fun π _ => hterm π),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hc]
  change (∫⁻ X : Config j, SFLean.Full.Thermal.Slab.symmetricKernel (.torus L) j r t
    (toStart X) (toStart X) ∂configLaw (.torus L) j) = _
  simp_rw [F2SAN006.symmetric_torus_project]
  have hproj : MeasurePreserving (OAI.HardSphere.project j L)
      (configLaw (.torus L) j) (SFLean.Full.Operators.torusLaw j L) := by
    rw [OPW009.torusLaw_eq]
    exact THW003.project_preserving j L
  exact hproj.lintegral_comp ((FOX002.symmetrizedKernel_measurable j L r
    (SFLean.Full.Thermal.Slab.duration t)).comp
      (f := fun X : SFLean.Full.Defs.Paths.Configuration j L => (X, X))
      (measurable_id.prodMk measurable_id))

theorem vacuum_diagonal (L : OAI.HardSphere.Length) (r : ℝ)
    (β : SFLean.Full.Defs.Paths.Duration) :
    (∫⁻ X, SFLean.Full.Defs.Paths.symmetrizedKernel 0 L r β X X
      ∂SFLean.Full.Operators.torusLaw 0 L) = 1 := by
  have hs : SFLean.Full.Defs.Paths.survives 0 L r = univ := by
    ext x
    simp [SFLean.Full.Defs.Paths.survives, SFLean.Full.Defs.Paths.allowed]
  have hk (X Y : SFLean.Full.Defs.Paths.Configuration 0 L) :
      SFLean.Full.Defs.Paths.killedKernel 0 L r β X Y = 1 := by
    rw [SFLean.Full.Defs.Paths.killedKernel, hs, SLW019.torus_bridge_univ]
    simp
  simp [SFLean.Full.Defs.Paths.symmetrizedKernel, hk, SFLean.Full.Operators.torusLaw]

end SFLean.Full.W.ARM09
