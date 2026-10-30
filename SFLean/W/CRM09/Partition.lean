module

public import SFLean.W.CRM09.SplitKernel

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CRM09
open SFLean.Full.Contrib SFLean.Full.Contrib.CRM SFLean.Full.Thermal.Energy

attribute [local irreducible] SFLean.Full.Thermal.Slab.labelledKernel

theorem NativePartitionSplitStatement_holds :
    SFLean.Full.Contrib.CRM.NativePartitionSplitStatement := by
  intro hb hc q hp j
  have hr : 0 < radius (energyParameters q) := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < q.T.val⁻¹ := inv_pos.mpr hp.2.2.2.1
  let U := coordinates (SUPC.region q)
  let r := radius (energyParameters q)
  let t := q.T.val⁻¹
  have hU : geometryValid (.container U) := hp.1
  have hg : pathGeometry (.container U) = (SUPC.native q).geometry := rfl
  have hopen := pathRegion_open U hU
  have hm := F2SAN006.measurable_labelledKernel (pathGeometry (.container U)) j r t hopen
  have hterm (π : Equiv.Perm (Fin j)) : Measurable (fun X : Config j =>
      SFLean.Full.Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r t
        (ARM.toStart X) (ARM.toStart (fun i => X (π i)))) := by
    have hperm : Measurable (fun X : Config j => fun i => X (π i)) :=
      Measurable.of_eval fun i => measurable_pi_apply (π i)
    have hpair : Measurable (fun X : Config j =>
        (ARM.toStart X, ARM.toStart (fun i => X (π i)))) :=
      (toStart_measurable j).prodMk ((toStart_measurable j).comp hperm)
    exact hm.comp (f := fun X : Config j =>
      (ARM.toStart X, ARM.toStart (fun i => X (π i)))) hpair
  have hfactor : ENNReal.ofReal ((j.factorial : ℝ)⁻¹) =
      (j.factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  symm
  unfold fullTrace
  change ENNReal.ofReal ((j.factorial : ℝ)⁻¹) *
    ∑ π : Equiv.Perm (Fin j), ∫⁻ X : Config j,
      ENNReal.ofReal
        (splitKernel (.container U) (zeroKernel (.container U)) r j (fun _ => 0) t
          X (fun i => X (π i))) ∂configLaw (.container U) j = _
  simp_rw [splitKernel_ofReal hb hc U hU r j t hr ht]
  rw [← lintegral_finsetSum _ (fun π _ => hterm π),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hfactor]
  change (∫⁻ X : Config j,
    SFLean.Full.Thermal.Slab.symmetricKernel (pathGeometry (.container U)) j r t
      (ARM.toStart X) (ARM.toStart X) ∂configLaw (.container U) j) = _
  have hdiag : Measurable (fun X : SFLean.Full.Defs.Paths.Start j =>
      SFLean.Full.Thermal.Slab.symmetricKernel (pathGeometry (.container U)) j r t X X) :=
    (F2SAN006.measurable_symmetricKernel (pathGeometry (.container U)) j r t hopen).comp
      (measurable_id.prodMk measurable_id)
  rw [← lintegral_map hdiag (toStart_measurable j), hc U j, hg]
  rfl

end SFLean.Full.W.CRM09
