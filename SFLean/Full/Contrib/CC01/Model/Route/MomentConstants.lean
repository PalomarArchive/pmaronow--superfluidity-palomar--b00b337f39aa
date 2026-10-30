module

public import SFLean.Full.Contrib.CC01.Model.Route.MomentTransfer

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Route
open SFLean.Full.NCRI SFLean.Full.Routes

/-- The two nominal seed estimates supplied by the completed area and winding machinery. -/
theorem area_nominal_certificate (R Rc : ℕ) (hRc : 1 ≤ Rc) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, ∃ ξ ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧
    ∀ H, 2^14 ≤ H → ∀ x,
      momentBound ((areaLaw H).prod (areaLaw H))
        (fun z => encounter R (polygon H x z.1) (polygon H x z.2))
        (fun z => softContact Rc (polygon H x z.1) (polygon H x z.2)) κ ξ C H := by
  obtain ⟨κ, hκ, ξ, hξ, C, hC, _, hA⟩ := route_nominal_moments R Rc hRc
  exact ⟨κ, hκ, ξ, hξ, C, hC, hA⟩

/-- Positive windows and uniform moments for arbitrary rare finite environments. -/
theorem all_field_area_moments (R Rc : ℕ) (hRc : 1 ≤ Rc) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, ∃ ξ ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧
    ∃ penv : ℝ → ℝ, (∀ c ≥ 0, 0 < penv c) ∧
    ∀ H, 2^14 ≤ H → ∀ x, ∀ c p ε : ℝ,
      0 ≤ c → 0 ≤ p → p ≤ penv c → 0 ≤ ε → ε ≤ κ/2 →
      ∀ β : Measure (Finset Vertex), IsProbabilityMeasure β →
      SFLean.Skeleton.RareEnvironment β p →
      (∫⁻ z, momentWeight H x R Rc c ε z ∂β.prod ((areaLaw H).prod (areaLaw H))) ≤
        ENNReal.ofReal (1+C/H) := by
  obtain ⟨κ, hκ, ξ, hξ, C, hC, hm⟩ := area_nominal_certificate R Rc hRc
  have hwindow (c : ℝ) := SFLean.Full.W.RTW012.ZetaWindowStatement_holds Rc hRc
    (max c 0) ξ (le_max_right _ _) hξ.1
  choose penv hpenv hwin using hwindow
  refine ⟨κ, hκ, ξ, hξ, C, hC, penv, fun c _ => hpenv c, ?_⟩
  intro H hH x c p ε hc hp hpp hε hεκ β hβ hrare
  have hw := hwin c p hp hpp
  rw [max_eq_left hc] at hw
  exact (area_environment_tilt H hH x R Rc hRc p c ε hp hc hε hw.1 β hβ hrare).trans
    (tiltedMoment_of_nominal H hH x R Rc κ ξ C p c ε hκ.1 hξ.1 hC hw.1 hε
      (by linarith) hw.2.2 (hm H hH x))

/-- Compatibility of the prepared constants with a nominal two-moment certificate. -/
def AreaScalarEndpointStatement : Prop :=
  ∀ d : Context, d.ready → ∀ c : ℝ, 0 < c → ∃ κ ξ C : ℝ,
    0 < κ ∧ 0 < ξ ∧ 0 ≤ C ∧ d.choices.constants.κ ≤ κ ∧ C ≤ d.choices.constants.Cfin c ∧
    qvalue d.choices.constants.Rc (endpointBase d c) c ≤ Real.exp (-2) ∧
    2*zeta d.choices.constants.Rc (endpointBase d c) c ≤ ξ ∧
    momentBound ((areaLaw d.H).prod (areaLaw d.H))
      (fun z => encounter d.choices.constants.R (polygon d.H (Concrete.corner d) z.1)
        (polygon d.H (Concrete.corner d) z.2))
      (fun z => softContact d.choices.constants.Rc (polygon d.H (Concrete.corner d) z.1)
        (polygon d.H (Concrete.corner d) z.2)) κ ξ C d.H

theorem area_tilt_of_scalars (he : AreaScalarEndpointStatement) : AreaTiltEndpointStatement := by
  intro d hd c hc
  obtain ⟨κ, ξ, C, hκ, hξ, hC, hκcmp, hCcmp, hq, hζ, hm⟩ := he d hd c hc
  have hs := hd.1.2.2 d.H (height_ready d hd) (Concrete.corner d)
  have hκready : 0 < d.choices.constants.κ := hs.2.2.2.2.2.1
  refine ⟨hq, ?_⟩
  apply (tiltedMoment_of_nominal d.H (height_ready d hd) (Concrete.corner d)
    d.choices.constants.R d.choices.constants.Rc κ ξ C (endpointBase d c) c
    (d.choices.constants.κ/2) hκ hξ hC hq (by positivity) (by linarith) hζ hm).trans
  apply ENNReal.ofReal_le_ofReal
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hCcmp (Nat.cast_nonneg d.H))

theorem area_moment_extension_of_scalars (he : AreaScalarEndpointStatement) :
    AreaMomentExtensionStatement := area_moment_extension_of_tilt (area_tilt_of_scalars he)

theorem route_moment_of_scalars (he : AreaScalarEndpointStatement) :
    RouteMomentStatement Concrete.F :=
  route_moment_of_extension (area_moment_extension_of_scalars he)

theorem routeSource_unused_nominal_fields (r : RouteChoice) (ξ Ch Cs : ℝ) :
    routeSource {r with constants := {r.constants with ξ := ξ, Ch := Ch, Cs := Cs}} ↔
      routeSource r := Iff.rfl

theorem routeRanges_unused_nominal_fields (r : RouteChoice) (ξ Ch Cs : ℝ) :
    routeRanges {r with constants := {r.constants with ξ := ξ, Ch := Ch, Cs := Cs}} ↔
      routeRanges r := Iff.rfl

end SFLean.Full.Contrib.CC01.Model.Route
