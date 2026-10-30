module

public import SFLean.Full.Contrib.CC01.Model.Route.Moment

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Route
open SFLean.Full.NCRI SFLean.Full.Routes

def endpointBase (d : Context) (c : ℝ) : ℝ := min 1 (d.choices.constants.penv c)

theorem endpointBase_range (d : Context) (hd : d.ready) (c : ℝ) (hc : 0 ≤ c) :
    endpointBase d c ∈ Ioc (0 : ℝ) 1 := by
  have hs := hd.1.2.2 d.H (height_ready d hd) (Concrete.corner d)
  exact ⟨lt_min zero_lt_one (hs.2.2.2.2.2.2.2.2.2.1 c hc).1, min_le_left _ _⟩

theorem rareEnvironment_mono {C : Type} [MeasurableSpace (Finset C)]
    (β : Measure (Finset C)) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (h : SFLean.Skeleton.RareEnvironment β p) : SFLean.Skeleton.RareEnvironment β q := by
  intro F
  exact (h F).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hp hpq _))

theorem momentWeight_mono (H : ℕ) (x : Vertex) (R Rc : ℕ) (c : ℝ)
    {ε ε' : ℝ} (h : ε ≤ ε') (z : Finset Vertex × (AreaSeed H × AreaSeed H)) :
    momentWeight H x R Rc c ε z ≤ momentWeight H x R Rc c ε' z := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact add_le_add (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) le_rfl

/-- The positive environmental exponent at the maximal permitted base and encounter coefficient. -/
def AreaEndpointMomentStatement : Prop :=
  ∀ d : Context, d.ready → ∀ c : ℝ, 0 < c →
    ∀ β : Measure (Finset Vertex), IsProbabilityMeasure β →
      (∀ᵐ V ∂β, V ⊆ (Local.active d.parameters).image Concrete.routeCellEquiv) →
      SFLean.Skeleton.RareEnvironment β (endpointBase d c) →
      (∫⁻ z, momentWeight d.H (Concrete.corner d) d.choices.constants.R
        d.choices.constants.Rc c (d.choices.constants.κ/2) z
        ∂β.prod ((areaLaw d.H).prod (areaLaw d.H))) ≤
        ENNReal.ofReal (1+d.choices.constants.Cfin c/d.H)

theorem area_moment_extension_iff_endpoint :
    AreaMomentExtensionStatement ↔ AreaEndpointMomentStatement := by
  constructor
  · intro he d hd c hc β hβ hactive hrare
    have hp := endpointBase_range d hd c hc.le
    have hs := hd.1.2.2 d.H (height_ready d hd) (Concrete.corner d)
    have hκ : 0 < d.choices.constants.κ := hs.2.2.2.2.2.1
    exact he d hd c hc.le (endpointBase d c) ⟨hp.1.le, hp.2⟩ (min_le_right _ _)
      (d.choices.constants.κ/2) ⟨by positivity, le_rfl⟩ β hβ hactive hrare
  · intro he d hd c hc p hp hpp ε hε β hβ hactive hrare
    by_cases hc0 : c = 0
    · subst c
      exact nominal_moment d.H (height_ready d hd) (Concrete.corner d) d.choices.constants
        (hd.1.2.2 d.H (height_ready d hd) (Concrete.corner d)) ε hε.1 hε.2 β hβ
    · have hpcap : p ≤ endpointBase d c := le_min hp.2 hpp
      have hrare' := rareEnvironment_mono β hp.1 hpcap hrare
      exact (lintegral_mono (momentWeight_mono d.H (Concrete.corner d)
        d.choices.constants.R d.choices.constants.Rc c hε.2)).trans
          (he d hd c (lt_of_le_of_ne hc (Ne.symm hc0)) β hβ hactive hrare')

theorem area_moment_extension_of_endpoint (he : AreaEndpointMomentStatement) :
    AreaMomentExtensionStatement := area_moment_extension_iff_endpoint.mpr he

theorem route_moment_of_endpoint (he : AreaEndpointMomentStatement) :
    RouteMomentStatement Concrete.F :=
  route_moment_of_extension (area_moment_extension_of_endpoint he)

end SFLean.Full.Contrib.CC01.Model.Route
