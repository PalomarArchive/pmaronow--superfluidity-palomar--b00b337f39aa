module

public import SFLean.Full.Contrib.CC01.Model.Row.PhysicalReadout

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI SFLean.Full.NCRI.Local SFLean.Surgery

theorem refreshFamily_lintegral_coded (hLocal : Local.PackageStatement)
    (d : Context) (hd : d.ready) (a : ℕ)
    (ha : a ∈ Finset.Icc 1 (Concrete.seed d (d.standing hd)
      (Concrete.stateEquiv d.parameters (d.standing hd))).m)
    (z : Concrete.Coordinates d.parameters × SFLean.Full.Routes.AreaSeed d.H)
    (hx : Move.goodCoordinate d (d.standing hd) z.1)
    (ht : (SFLean.Full.Torus.canonicalModel (Concrete.seed d (d.standing hd)
      (Concrete.stateEquiv d.parameters (d.standing hd)))).accepted a (z.2,z.1)
        {q | ¬Move.goodCoordinate d (d.standing hd) q} = 0)
    (side : Bool) (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ m, occurrenceTest side f m ∂Move.refreshFamily d (d.standing hd)
      (Concrete.stateEquiv d.parameters (d.standing hd)) a z) =
        codedGroup d (d.standing hd) a side f z := by
  let hs := d.standing hd
  let e := Concrete.stateEquiv d.parameters hs
  let S := Concrete.seed d hs e
  let T := SFLean.Full.Torus.canonicalModel S
  have hc : T.ConstructionLaws := (Move.canonical_seed_laws hLocal d hd).2
  by_cases hgood : z.1.val.1 ∈ T.good
  · let D : Set (Concrete.Coordinates d.parameters) := {q | ¬Move.goodCoordinate d hs q}
    let g : Concrete.Coordinates d.parameters → ℝ≥0∞ := D.indicator (fun _ => 1)
    have hD : MeasurableSet D := (Move.measurableSet_goodCoordinate d hs).compl
    have hg : Measurable g := measurable_const.indicator hD
    have he := (hc.1 a ha).2.2 z.1.val.1 hgood z.2 g hg (Concrete.decodeState d.parameters z.1)
    change (∫⁻ q, g q ∂T.accepted a (z.2,Concrete.embedState d.parameters z.1.val.1
      (Concrete.decodeState d.parameters z.1))) = _ at he
    rw [Concrete.embed_decode] at he
    have htz : (∫⁻ q, g q ∂T.accepted a (z.2,z.1)) = 0 := by
      let ρ : Measure (Concrete.Coordinates d.parameters) := T.accepted a (z.2,z.1)
      have ht0 : ρ D = 0 := ht
      change (∫⁻ q, D.indicator (fun _ => (1 : ℝ≥0∞)) q ∂ρ) = 0
      rw [lintegral_indicator_const hD, ht0, mul_zero]
    have hsum : (∑ u : LabeledRoute S.geom (S.rows z.1.val.1) a,
        (S.fiber z.1.val.1).qAct u.selected u.perm (fun τ => u.R S.router τ z.2)
          (fun τ ω => g (S.embed z.1.val.1 ⟨τ,ω⟩))
          (Concrete.decodeState d.parameters z.1).matching
          (Concrete.decodeState d.parameters z.1).paths) = 0 := he.symm.trans htz
    change (∫⁻ m, occurrenceTest side f m ∂(if z.1.val.1 ∈ T.good then
      ∑ u, Concrete.labeledMeasure d hs e z.1 a z.2 u else 0)) = _
    rw [if_pos hgood, lintegral_finsetSum_measure]
    unfold codedGroup
    rw [if_pos hgood]
    unfold Move.markedAct Move.markedSum
    apply Finset.sum_congr rfl
    intro u hu
    rw [Move.lintegral_labeledMeasure d hs e z.1 a z.2 u (occurrenceTest side f)
      (measurable_occurrenceTest side f hf)]
    exact qAct_readout_eq_coded d hs z.1 a u z.2 hx
      ((Finset.sum_eq_zero_iff.mp hsum) u hu) side f hf
  · change (∫⁻ m, occurrenceTest side f m ∂(if z.1.val.1 ∈ T.good then
      ∑ u, Concrete.labeledMeasure d hs e z.1 a z.2 u else 0)) = _
    rw [if_neg hgood, lintegral_zero_measure]
    unfold codedGroup
    rw [if_neg hgood]

theorem actual_intensity_eq_coded (hLocal : Local.PackageStatement)
    (d : Context) (hd : d.ready) (side : Bool)
    (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂Concrete.rowIntensity (Concrete.F d).moves side) =
      codedIntensityTest d (d.standing hd) side f := by
  rw [intensity_lintegral _ side f hf, Concrete.F, Concrete.bundle_ready d hd]
  let hs := d.standing hd
  let e := Concrete.stateEquiv d.parameters hs
  let S := Concrete.seed d hs e
  let μ : Measure (Concrete.Coordinates d.parameters) := (markedSlab d.parameters).map e
  let ν : Measure (SFLean.Full.Routes.AreaSeed d.H) := SFLean.Full.Routes.areaLaw d.H
  change (∫⁻ m, occurrenceTest side f m ∂Concrete.moveMeasure d hs e) = _
  unfold Concrete.moveMeasure codedIntensityTest
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  change (∫⁻ m, occurrenceTest side f m ∂(μ.prod ν).bind (Move.refreshFamily d hs e a)) =
    ∫⁻ z, codedGroup d hs a side f z ∂μ.prod ν
  rw [Measure.lintegral_bind (Move.refresh_measurable hLocal d hd a ha).aemeasurable
    (measurable_occurrenceTest side f hf).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [Move.accepted_nullTargets hLocal d hd a ha] with z hz
  exact refreshFamily_lintegral_coded hLocal d hd a ha z hz.1 hz.2 side f hf

end SFLean.Full.Contrib.CC01.Model.Row
