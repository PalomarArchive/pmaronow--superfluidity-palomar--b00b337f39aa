module

public import SFLean.Full.Contrib.CC01.Model.Route.MomentConstants

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Route
open SFLean.Full.NCRI SFLean.Full.Routes

def FullAreaMomentSource (r : SFLean.Skeleton.RouteConstants) : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x, ∀ c p ε : ℝ,
    0 ≤ c → 0 ≤ p → p ≤ r.penv c → 0 ≤ ε → ε ≤ r.κ/2 →
    ∀ β : Measure (Finset Vertex), IsProbabilityMeasure β →
      SFLean.Skeleton.RareEnvironment β p →
      (∫⁻ z, momentWeight H x r.R r.Rc c ε z ∂β.prod ((areaLaw H).prod (areaLaw H))) ≤
        ENNReal.ofReal (1+r.Cfin c/H)

/-- Retain the deterministic router constants and install one unrestricted moment certificate. -/
theorem selected_source : ∃ r : SFLean.Skeleton.RouteConstants,
    r.R = 123 ∧ r.Rc = 125 ∧ (∀ c ≥ 0, 1 ≤ r.Cfin c) ∧
    (∀ H, 2^14 ≤ H → ∀ x,
      SFLean.Skeleton.H5 (areaModel H x) (cubeCells H x) H r) ∧
    FullAreaMomentSource r := by
  obtain ⟨κ₀, ξ₀, C₀, Cacc, penv₀, _, _, _, _, _, _, hA⟩ :=
    SFLean.Full.Contrib.CC01.Stiffness.route_package 123 125 (by norm_num) (by norm_num)
  let old := routeConstants 123 125 κ₀ ξ₀ C₀ Cacc penv₀
  obtain ⟨κ, hκ, ξ, hξ, C, hC, penv, hpenv, hm⟩ :=
    all_field_area_moments 123 125 (by norm_num)
  let r : SFLean.Skeleton.RouteConstants :=
    {old with κ := κ, ξ := ξ, Ch := C, Cs := C, penv := penv, Cfin := fun _ => max 1 C}
  have hfull : FullAreaMomentSource r := by
    intro H hH x c p ε hc hp hpp hε hεκ β hβ hrare
    apply (hm H hH x c p ε hc hp hpp hε hεκ β hβ hrare).trans
    apply ENNReal.ofReal_le_ofReal
    exact add_le_add le_rfl
      (div_le_div_of_nonneg_right (le_max_right (1 : ℝ) C) (Nat.cast_nonneg H))
  refine ⟨r, rfl, rfl, fun _ _ => le_max_left _ _, ?_, hfull⟩
  intro H hH x
  obtain ⟨hsk, hr, hprob, hR, hRc, _, hp0, hacc, hch, _, hav, hrej, hstab, _⟩ := hA H hH x
  refine ⟨hsk, hr, hprob, hR, hRc, hκ.1, hp0, hacc, hch,
    fun c hc => ⟨hpenv c hc, hC.trans (le_max_right _ _)⟩, hav, hrej, hstab, ?_⟩
  intro c p ε β hc hp hpp hε hεκ hβ _ hrare
  letI := SFLean.Full.W.RTW063.areaLaw_probability H
  have hb := hfull H hH x c p ε hc hp hpp hε hεκ β hβ hrare
  change (∫⁻ z, momentWeight H x 123 125 c ε z ∂β.prod ((areaLaw H).prod (areaLaw H))) ≤ _ at hb
  have hstat := SFLean.Full.W.RTW068.StatisticsMeasurableStatement_holds.2 H 123 125 hH x
  have hi := SFLean.Full.W.RTW005.iterated_bound β (areaLaw H)
    (fun z => (encounter 123 (polygon H x z.1) (polygon H x z.2) : ℝ))
    (fun z => (overlap 125 z.1 (polygon H x z.2.1) (polygon H x z.2.2) : ℝ))
    hstat.1 ((measurable_of_countable _).comp hstat.2.2) ε c (1+r.Cfin c/H)
  apply hi
  exact (le_of_eq (lintegral_prod (μ := β) (ν := (areaLaw H).prod (areaLaw H))
    (momentWeight H x 123 125 c ε)
    (measurable_momentWeight H hH x 123 125 c ε).aemeasurable).symm).trans hb

end SFLean.Full.Contrib.CC01.Model.Route
