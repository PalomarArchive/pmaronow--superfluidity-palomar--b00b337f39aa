module

public import SFLean.Full.Contrib.CC01.Model.Route.SelectedChoices
public import SFLean.Full.Contrib.CC01.Model.Route.Solution

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Route
open SFLean.Full.NCRI SFLean.Full.Routes

theorem ready_moment_of_source (d : Context) (hd : d.ready)
    (hfull : FullAreaMomentSource d.choices.constants) :
    MomentAt d (Concrete.readyBundle d hd) := by
  have ht : letI : MeasurableSpace (Finset Vertex) := ⊤
      ∀ c p ε : ℝ, 0 ≤ c → 0 ≤ p → p ≤ d.choices.constants.penv c →
      0 ≤ ε → ε ≤ d.choices.constants.κ/2 →
      ∀ β : Measure (Finset Vertex), IsProbabilityMeasure β →
      SFLean.Skeleton.RareEnvironment β p →
      (∫⁻ z, momentWeight d.H (Concrete.corner d) d.choices.constants.R
        d.choices.constants.Rc c ε z ∂β.prod ((areaLaw d.H).prod (areaLaw d.H))) ≤
        ENNReal.ofReal (1+d.choices.constants.Cfin c/d.H) := by
    rw [← environment_top]
    exact hfull d.H (height_ready d hd) (Concrete.corner d)
  letI : MeasurableSpace (Finset Vertex) := ⊤
  intro c hc p hp hpp ε hε β hβ hpres
  have hs := hd.1.2.2 d.H (height_ready d hd) (Concrete.corner d)
  have hRc : 1 ≤ d.choices.constants.Rc := by
    have hR := hs.2.2.2.1
    have hRc := hs.2.2.2.2.1
    omega
  change @Measure (Finset Vertex) ⊤ at β
  have hb := ht c p ε hc hp.1 hpp hε.1 hε.2 β hβ hpres.2
  change (∫⁻ z : Finset Vertex × (AreaSeed d.H × AreaSeed d.H),
    ENNReal.ofReal (Real.exp (ε * SFLean.Surgery.encounter (surgeryGeom 0)
    d.choices.constants.R (polygon d.H (Concrete.corner d) z.2.1)
      (polygon d.H (Concrete.corner d) z.2.2) +
    c * SFLean.Surgery.Astar (areaRouteMap d.H (Concrete.corner d)) d.choices.constants.Rc
      z.1 z.2.1 z.2.2)) ∂β.prod ((areaLaw d.H).prod (areaLaw d.H))) ≤ _
  simp_rw [encounterDictionary, area_Astar _ _ _ hRc]
  exact hb

theorem moment_of_selected (d : Context) (hd : d.ready)
    (hfull : FullAreaMomentSource d.choices.constants) :
    SFLean.SkeletonB.H5d (base d (Concrete.F d))
      (surgeryConstants d.choices.toRouteChoice) d.H := by
  change MomentAt d (Concrete.bundle d)
  exact (congrArg (MomentAt d) (Concrete.bundle_ready d hd)).mpr
    (ready_moment_of_source d hd hfull)

theorem routing_selected (hLocal : Local.PackageStatement)
    (hArea : AreaRouteDictionaryStatement) (d : Context) (hd : d.ready)
    (hfull : FullAreaMomentSource d.choices.constants) :
    SFLean.SkeletonB.H5 (base d (Concrete.F d))
      (surgeryConstants d.choices.toRouteChoice) d.H := by
  obtain ⟨hsk, henv, hprob, hroute, hlist, hbad, hvuln, hav, hstab⟩ :=
    route_coding hLocal hArea d hd
  have hsource := hd.1.2.2 d.H (height_ready d hd) (Concrete.corner d)
  obtain ⟨_, _, _, hR, hRc, hκ, hp0, _, _, hpenv, _⟩ := hsource
  refine ⟨hsk, (Concrete.borel_coding hLocal d hd).2.1, henv, hprob, hκ, hp0,
    (fun c hc => (hpenv c hc).1), ?_, hRc, hroute, hlist, hbad, hvuln, hav, hstab,
    fun _ _ => ⟨route_rejection hLocal d hd, moment_of_selected d hd hfull⟩⟩
  change max 123 1 ≤ d.choices.constants.R
  simpa using hR

end SFLean.Full.Contrib.CC01.Model.Route
