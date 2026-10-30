module

public import SFLean.Full.Contrib.CC01.Model.Concrete.RawSum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem raw_carrier (hLocal : Local.PackageStatement) (p : Parameters) (hs : standing p)
    (hcfg : (configuration p.Ω p.N (side p) (r p)).Nonempty) :
    ∀ᵐ E ∂exposedLaw p, 0 < Xi p E ∧
      ∀ᵐ z ∂matchingRaw p E, selected p z ∧ expose p z = E := by
  have hpos : ∀ᵐ E ∂exposedLaw p, 0 < Xi p E ∧ Xi p E < ⊤ := by
    rcases hLocal with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩
    exact h p hs hcfg
  have hversion : ∀ E, conditionalKernel p E = conditionalLaw p E := by
    rcases hLocal with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩
    exact (h p hs).1
  have hdis : markedSlab p = (exposedLaw p).bind (conditionalKernel p) ∧
      ∀ᵐ E ∂exposedLaw p, ∀ᵐ z ∂conditionalKernel p E, expose p z = E := by
    rcases hLocal with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩
    exact h p hs hcfg
  have hsel : ∀ᵐ E ∂exposedLaw p, ∀ᵐ z ∂conditionalKernel p E, selected p z := by
    apply Measure.ae_ae_of_ae_comp
    rw [← hdis.1]
    exact SFLean.Full.W.LNX034.markedSlab_selected p hs.1.1
  filter_upwards [hpos, hdis.2, hsel] with E hE hconc hselected
  refine ⟨hE.1, ?_⟩
  have hnorm : ∀ᵐ z ∂conditionalKernel p E, selected p z ∧ expose p z = E :=
    hselected.and hconc
  rw [hversion E, conditionalLaw, ite_eq_left ⟨hE.1.ne',hE.2.ne⟩] at hnorm
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr hE.2.ne)).mp hnorm

def RawAt (d : Context) (B : Bundle d) : Prop :=
  ∀ᵐ E ∂exposedLaw d.parameters,
    (matchingRaw d.parameters E).map B.state =
      SFLean.Full.W.F2LTO025.embeddedRaw (base d B.data) (B.exposure E)

theorem state_raw_matching (hLocal : Local.PackageStatement) (d : Context)
    (hs : standing d.parameters)
    (hcfg : (configuration d.parameters.Ω d.parameters.N (side d.parameters)
      (r d.parameters)).Nonempty) :
    ∀ᵐ E ∂exposedLaw d.parameters,
      (matchingRaw d.parameters E).map (stateEquiv d.parameters hs) =
        ∑ τ : ↥(rowSet d.parameters E) ≃ ↥(slotSet d.parameters E),
          ((localFiber d.parameters E).M τ).map
            (fun ω => embedState d.parameters E ⟨τ,ω⟩) := by
  let p := d.parameters
  let e := stateEquiv p hs
  filter_upwards [raw_carrier hLocal p hs hcfg] with E hE
  have hne : matchingRaw p E ≠ 0 := by
    intro hh
    have := hE.1
    simp only [Xi, hh, Measure.coe_zero, Pi.zero_apply, lt_self_iff_false] at this
  haveI : Filter.NeBot (ae (matchingRaw p E)) := ae_neBot.mpr hne
  obtain ⟨z,hz⟩ := hE.2.exists
  have hatt : attained p E := ⟨z,hz⟩
  apply (MeasurableEmbedding.subtype_coe (measurableSet_coordinateValid p)).map_injective
  calc
    _ = (matchingRaw p E).map (fun w => (e w).val) :=
      Measure.map_map (measurable_subtype_coe :
        Measurable (fun q : Coordinates p => q.val)) e.measurable
    _ = (matchingRaw p E).map (physicalReadout p E) := by
      apply Measure.map_congr
      filter_upwards [hE.2] with w hw
      change (e w).val = physicalReadout p E w
      rw [stateEquiv_selected p hs w hw.1]
      change markedCoordinates p w = physicalReadout p E w
      have hr : retained p w.2 = rowSet p E := by
        rw [rowSet_attained p E hatt, ← hw.2]
        rfl
      simp only [markedCoordinates, physicalReadout, hw.2, hr]
    _ = _ := coordinate_matching p E hatt
    _ = _ := by
      rw [Measure.map_finset_sum' measurable_subtype_coe.aemeasurable]
      apply Finset.sum_congr rfl
      intro τ _
      exact (Measure.map_map (measurable_subtype_coe :
        Measurable (fun q : Coordinates p => q.val))
        ((measurable_embedState p E).comp (SFLean.Surgery.measurable_state_mk τ))).symm

theorem ready_raw_matching (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
    RawAt d (readyBundle d hd) :=
  state_raw_matching hLocal d (d.standing hd) hd.2.2.2.2.2.2.2.2.2.2

theorem raw_matching : RawMatchingStatement F C := by
  intro hLocal d hd
  change RawAt d (bundle d)
  exact (congrArg (RawAt d) (bundle_ready d hd)).mpr (ready_raw_matching hLocal d hd)

end SFLean.Full.Contrib.CC01.Model.Concrete
