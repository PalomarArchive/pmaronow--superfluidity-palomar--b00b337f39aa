module

public import SFLean.Full.Contrib.CC01.Model.Route.Rejection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Route
open SFLean.Full.NCRI SFLean.Full.Routes

def momentWeight (H : ℕ) (x : Vertex) (R Rc : ℕ) (c ε : ℝ)
    (z : Finset Vertex × (AreaSeed H × AreaSeed H)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ε * encounter R (polygon H x z.2.1) (polygon H x z.2.2) +
    c * overlap Rc z.1 (polygon H x z.2.1) (polygon H x z.2.2)))

theorem measurable_momentWeight (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex)
    (R Rc : ℕ) (c ε : ℝ) : Measurable (momentWeight H x R Rc c ε) := by
  have hs := SFLean.Full.W.RTW068.StatisticsMeasurableStatement_holds.2 H R Rc hH x
  have ho : Measurable (fun z : Finset Vertex × (AreaSeed H × AreaSeed H) =>
      (overlap Rc z.1 (polygon H x z.2.1) (polygon H x z.2.2) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hs.2.2
  exact ENNReal.measurable_ofReal.comp
    ((((hs.1.comp measurable_snd).const_mul ε).add (ho.const_mul c)).exp)

theorem moment_cube (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex)
    (rc : SFLean.Skeleton.RouteConstants)
    (hs : SFLean.Skeleton.H5 (areaModel H x) (cubeCells H x) H rc)
    (c p ε : ℝ) (β : Measure (Finset Vertex)) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hpp : p ≤ rc.penv c) (hε : 0 ≤ ε) (hεκ : ε ≤ rc.κ/2)
    (hβ : IsProbabilityMeasure β) (hactive : ∀ᵐ B ∂β, B ⊆ cubeCells H x)
    (hrare : SFLean.Skeleton.RareEnvironment β p) :
    (∫⁻ z, momentWeight H x rc.R rc.Rc c ε z
      ∂β.prod ((areaLaw H).prod (areaLaw H))) ≤ ENNReal.ofReal (1+rc.Cfin c/H) := by
  letI := SFLean.Full.W.RTW063.areaLaw_probability H
  have hm := hs.2.2.2.2.2.2.2.2.2.2.2.2.2 c p ε β hc hp hpp hε hεκ hβ hactive hrare
  have hf := measurable_momentWeight H hH x rc.R rc.Rc c ε
  rw [lintegral_prod _ hf.aemeasurable]
  apply le_trans (le_of_eq (lintegral_congr (fun B => ?_))) hm
  exact lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable

theorem empty_rare :
    SFLean.Skeleton.RareEnvironment (Measure.dirac (∅ : Finset Vertex)) 0 := by
  intro F
  rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases hF : F = ∅
  · subst F
    simp
  · have hh : (∅ : Finset Vertex) ∉ {B : Finset Vertex | F ⊆ B} := by
      simpa only [Set.mem_ofPred_eq, Finset.subset_empty] using hF
    rw [Set.indicator_of_notMem hh]
    exact bot_le

theorem zero_environment (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex) (R Rc : ℕ)
    (ε : ℝ) (β : Measure (Finset Vertex)) (hβ : IsProbabilityMeasure β) :
    (∫⁻ z, momentWeight H x R Rc 0 ε z ∂β.prod ((areaLaw H).prod (areaLaw H))) =
      ∫⁻ z, momentWeight H x R Rc 0 ε (∅, z) ∂(areaLaw H).prod (areaLaw H) := by
  letI := hβ
  letI := SFLean.Full.W.RTW063.areaLaw_probability H
  rw [lintegral_prod _ (measurable_momentWeight H hH x R Rc 0 ε).aemeasurable]
  simp only [momentWeight, zero_mul, add_zero, lintegral_const, measure_univ, mul_one]

theorem nominal_moment (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex)
    (rc : SFLean.Skeleton.RouteConstants)
    (hs : SFLean.Skeleton.H5 (areaModel H x) (cubeCells H x) H rc)
    (ε : ℝ) (hε : 0 ≤ ε) (hεκ : ε ≤ rc.κ/2)
    (β : Measure (Finset Vertex)) (hβ : IsProbabilityMeasure β) :
    (∫⁻ z, momentWeight H x rc.R rc.Rc 0 ε z
      ∂β.prod ((areaLaw H).prod (areaLaw H))) ≤ ENNReal.ofReal (1+rc.Cfin 0/H) := by
  have hp := hs.2.2.2.2.2.2.2.2.2.1 0 le_rfl
  have he := moment_cube H hH x rc hs 0 0 ε (Measure.dirac ∅) le_rfl le_rfl hp.1.le
    hε hεκ inferInstance ((ae_dirac_iff MeasurableSet.of_discrete).mpr
      (Finset.empty_subset _)) empty_rare
  rw [zero_environment H hH x rc.R rc.Rc ε β hβ,
    ← zero_environment H hH x rc.R rc.Rc ε (Measure.dirac ∅) inferInstance]
  exact he

/-- The remaining finite-environment estimate, with the originally prepared constants. -/
def AreaMomentExtensionStatement : Prop :=
  ∀ d : Context, d.ready → ∀ c : ℝ, 0 ≤ c → ∀ p ∈ Icc (0 : ℝ) 1,
    p ≤ d.choices.constants.penv c → ∀ ε ∈ Icc (0 : ℝ) (d.choices.constants.κ/2),
    ∀ β : Measure (Finset Vertex), IsProbabilityMeasure β →
      (∀ᵐ V ∂β, V ⊆ (Local.active d.parameters).image Concrete.routeCellEquiv) →
      SFLean.Skeleton.RareEnvironment β p →
      (∫⁻ z, momentWeight d.H (Concrete.corner d) d.choices.constants.R
        d.choices.constants.Rc c ε z ∂β.prod ((areaLaw d.H).prod (areaLaw d.H))) ≤
        ENNReal.ofReal (1+d.choices.constants.Cfin c/d.H)

def MomentAt (d : Context) (B : Concrete.Bundle d) : Prop :=
  SFLean.SkeletonB.H5d (base d B.data) (surgeryConstants d.choices.toRouteChoice) d.H

theorem area_Astar (H : ℕ) (x : Vertex) (Rc : ℕ) (hRc : 1 ≤ Rc)
    (V : Finset Vertex) (ω ω' : AreaSeed H) :
    SFLean.Surgery.Astar (areaRouteMap H x) Rc V ω ω' =
      overlap Rc V (polygon H x ω) (polygon H x ω') :=
  SFLean.Full.W.RTW001.AstarDictionaryStatement_holds 0 (AreaSeed H) (polygon H x)
    (areaRouter H x) Rc V ω ω' (Or.inl rfl) hRc

theorem ready_moment_of_extension (he : AreaMomentExtensionStatement)
    (d : Context) (hd : d.ready) : MomentAt d (Concrete.readyBundle d hd) := by
  have ht : letI : MeasurableSpace (Finset Vertex) := ⊤
      ∀ c : ℝ, 0 ≤ c → ∀ p ∈ Icc (0 : ℝ) 1, p ≤ d.choices.constants.penv c →
      ∀ ε ∈ Icc (0 : ℝ) (d.choices.constants.κ/2),
      ∀ β : Measure (Finset Vertex), IsProbabilityMeasure β →
      (∀ᵐ V ∂β, V ⊆ (Local.active d.parameters).image Concrete.routeCellEquiv) →
      SFLean.Skeleton.RareEnvironment β p →
      (∫⁻ z, momentWeight d.H (Concrete.corner d) d.choices.constants.R
        d.choices.constants.Rc c ε z ∂β.prod ((areaLaw d.H).prod (areaLaw d.H))) ≤
        ENNReal.ofReal (1+d.choices.constants.Cfin c/d.H) := by
    rw [← environment_top]
    exact he d hd
  letI : MeasurableSpace (Finset Vertex) := ⊤
  intro c hc p hp hpp ε hε β hβ hpres
  have hH := height_ready d hd
  have hs := hd.1.2.2 d.H hH (Concrete.corner d)
  have hRc : 1 ≤ d.choices.constants.Rc := by
    have hR := hs.2.2.2.1
    have hRc := hs.2.2.2.2.1
    omega
  change @Measure (Finset Vertex) ⊤ at β
  have hb := ht c hc p hp hpp ε hε β hβ hpres.1 hpres.2
  change (∫⁻ z : Finset Vertex × (AreaSeed d.H × AreaSeed d.H),
    ENNReal.ofReal (Real.exp (ε * SFLean.Surgery.encounter (surgeryGeom 0)
    d.choices.constants.R (polygon d.H (Concrete.corner d) z.2.1)
      (polygon d.H (Concrete.corner d) z.2.2) +
    c * SFLean.Surgery.Astar (areaRouteMap d.H (Concrete.corner d)) d.choices.constants.Rc
      z.1 z.2.1 z.2.2)) ∂β.prod ((areaLaw d.H).prod (areaLaw d.H))) ≤ _
  simp_rw [encounterDictionary, area_Astar _ _ _ hRc]
  exact hb

theorem route_moment_of_extension (he : AreaMomentExtensionStatement) :
    RouteMomentStatement Concrete.F := by
  intro _ d hd
  change MomentAt d (Concrete.bundle d)
  exact (congrArg (MomentAt d) (Concrete.bundle_ready d hd)).mpr
    (ready_moment_of_extension he d hd)

end SFLean.Full.Contrib.CC01.Model.Route
