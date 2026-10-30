module

public import SFLean.Full.Contrib.CC01.Model.Move.Rates
public import SFLean.Full.Contrib.CC01.Model.Move.AreaReadout

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete

/-- The family used literally in the definition of the fixed move measure. -/
def refreshFamily (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters) (a : ℕ)
    (z : Concrete.Coordinates d.parameters × SFLean.Full.Routes.AreaSeed d.H) :
    Measure (SFLean.Full.NCRI.Move d.count) :=
  if z.1.val.1 ∈ (SFLean.Full.Torus.canonicalModel (seed d hs e)).good then
    ∑ u, labeledMeasure d hs e z.1 a z.2 u else 0

/-- Remaining Borel obligation, stated for the actual guarded labelled family. -/
def RefreshMeasurableStatement : Prop :=
  Local.PackageStatement → ∀ d (hd : d.ready),
    ∀ a ∈ Finset.Icc 1 (seed d (d.standing hd)
      (stateEquiv d.parameters (d.standing hd))).m,
      Measurable (refreshFamily d (d.standing hd)
        (stateEquiv d.parameters (d.standing hd)) a)

theorem refreshFamily_mass_le_one (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters) (a : ℕ)
    (z : Concrete.Coordinates d.parameters × SFLean.Full.Routes.AreaSeed d.H) :
    refreshFamily d hs e a z univ ≤ 1 := by
  unfold refreshFamily
  split_ifs
  · exact sum_labeledMeasure_mass_le_one d hs e z.1 a z.2
  · simp

theorem moveMeasure_mass_le_one (d : Context) (hd : d.ready)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (hm : ∀ a ∈ Finset.Icc 1 (seed d (d.standing hd) e).m,
      Measurable (refreshFamily d (d.standing hd) e a)) :
    moveMeasure d (d.standing hd) e univ ≤ 1 := by
  let S := seed d (d.standing hd) e
  letI : IsProbabilityMeasure (markedSlab d.parameters) :=
    SFLean.Full.W.LNX034.markedSlab_probability d.parameters (d.standing hd)
      hd.2.2.2.2.2.2.2.2.2.2
  letI : IsProbabilityMeasure S.μ :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  letI : IsProbabilityMeasure S.skelLaw := SFLean.Full.W.RTW063.areaLaw_probability d.H
  have hmass (a : ℕ) (ha : a ∈ Finset.Icc 1 S.m) :
      ((S.μ.prod S.skelLaw).bind (refreshFamily d (d.standing hd) e a)) univ ≤ 1 := by
    rw [Measure.bind_apply MeasurableSet.univ (hm a ha).aemeasurable]
    calc
      _ ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂S.μ.prod S.skelLaw :=
        lintegral_mono (refreshFamily_mass_le_one d (d.standing hd) e a)
      _ = 1 := by simp
  change ((S.m : ℝ≥0∞)⁻¹ • ∑ a ∈ Finset.Icc 1 S.m,
    (S.μ.prod S.skelLaw).bind (refreshFamily d (d.standing hd) e a)) univ ≤ 1
  rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  calc
    _ ≤ (S.m : ℝ≥0∞)⁻¹ * ∑ _a ∈ Finset.Icc 1 S.m, (1 : ℝ≥0∞) := by
      exact _root_.mul_le_mul_right (Finset.sum_le_sum hmass) _
    _ ≤ 1 := by
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
        Nat.add_sub_cancel]
      exact ENNReal.inv_mul_le_one _

theorem moveMeasure_finite (d : Context) (hd : d.ready)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (hm : ∀ a ∈ Finset.Icc 1 (seed d (d.standing hd) e).m,
      Measurable (refreshFamily d (d.standing hd) e a)) :
    IsFiniteMeasure (moveMeasure d (d.standing hd) e) :=
  ⟨(moveMeasure_mass_le_one d hd e hm).trans_lt ENNReal.one_lt_top⟩

theorem refreshFamily_area_bounds (hdict : AreaRouteDictionaryStatement)
    (d : Context) (hd : d.ready)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters) (a : ℕ)
    (z : Concrete.Coordinates d.parameters × SFLean.Full.Routes.AreaSeed d.H) :
    ∀ᵐ m ∂refreshFamily d (d.standing hd) e a z,
      ((d.H/64 : ℕ) : ℝ)^2/250 ≤ routeArea m ∧
      lengthReal m ≤ 124*((d.H/64 : ℕ) : ℝ) ∧
      |routeArea m| ≤ (124*((d.H/64 : ℕ) : ℝ))^2/16 := by
  unfold refreshFamily
  split_ifs
  · apply ae_finsetSum_measure_iff.mpr
    intro u _
    exact labeledMeasure_area_bounds hdict d hd e z.1 a z.2 u
  · simp

theorem moveMeasure_area_bounds (hdict : AreaRouteDictionaryStatement)
    (d : Context) (hd : d.ready)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (hm : ∀ a ∈ Finset.Icc 1 (seed d (d.standing hd) e).m,
      Measurable (refreshFamily d (d.standing hd) e a)) :
    ∀ᵐ m ∂moveMeasure d (d.standing hd) e,
      ((d.H/64 : ℕ) : ℝ)^2/250 ≤ routeArea m ∧
      lengthReal m ≤ 124*((d.H/64 : ℕ) : ℝ) ∧
      |routeArea m| ≤ (124*((d.H/64 : ℕ) : ℝ))^2/16 := by
  unfold moveMeasure
  apply Measure.ae_smul_measure
  apply ae_finsetSum_measure_iff.mpr
  intro a ha
  apply SFLean.Full.W.LNX034.ae_bind_of_ae _ _ (hm a ha)
  · exact (measurableSet_le measurable_const (measurable_routeArea d.count)).inter
      ((measurableSet_le (measurable_lengthReal d.count) measurable_const).inter
        (measurableSet_le (measurable_routeArea d.count).abs measurable_const))
  · exact Filter.Eventually.of_forall (refreshFamily_area_bounds hdict d hd e a)

theorem route_area_of_refresh_measurable (hm : RefreshMeasurableStatement) :
    RouteAreaStatement Concrete.F := by
  intro hLocal hdict d hd
  let hs := d.standing hd
  let e := stateEquiv d.parameters hs
  have hm' := hm hLocal d hd
  letI := moveMeasure_finite d hd e hm'
  have hb := moveMeasure_area_bounds hdict d hd e hm'
  have ha : Integrable routeArea (moveMeasure d hs e) :=
    Integrable.of_bound (measurable_routeArea d.count).aestronglyMeasurable
      ((124*((d.H/64 : ℕ) : ℝ))^2/16) (hb.mono fun _ h => h.2.2)
  have hl : Integrable lengthReal (moveMeasure d hs e) :=
    Integrable.of_bound (measurable_lengthReal d.count).aestronglyMeasurable
      (124*((d.H/64 : ℕ) : ℝ)) (hb.mono fun m h => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (routeLength m))]
        exact h.2.1)
  have hout : Integrable routeArea (readyBundle d hd).data.moves ∧
      Integrable lengthReal (readyBundle d hd).data.moves ∧
      ∀ᵐ m ∂(readyBundle d hd).data.moves,
        ((d.H/64 : ℕ) : ℝ)^2/250 ≤ routeArea m ∧
        lengthReal m ≤ 124*((d.H/64 : ℕ) : ℝ) :=
    ⟨ha,hl,hb.mono fun _ h => ⟨h.1,h.2.1⟩⟩
  simpa only [Concrete.F, bundle_ready d hd] using hout

end SFLean.Full.Contrib.CC01.Model.Move
