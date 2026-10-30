module

public import SFLean.W.RTW056.AreaBounds
public import SFLean.W.RTW056.ConditionalSums

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW056
open SFLean.Full.Routes

theorem AreaFutureAssemblyStatement_holds :
    SFLean.Full.Routes.AreaFutureAssemblyStatement := by
  intro hp _hs hstep R Rc hRc
  obtain ⟨C,hC,hdecay⟩ := hstep R Rc hRc
  have hB : 0 ≤ C*decaySum := mul_nonneg hC decay_sum_nonneg
  refine ⟨C*decaySum,hB,?_⟩
  intro H hH x
  let μ := (areaLaw H).prod (areaLaw H)
  let T := areaTests H R Rc x
  have := probability_areaLaw H
  have hprob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hint (v : ℕ) : Integrable (T.hard v) μ ∧ Integrable (T.soft v) μ :=
    area_test_integrable hp H R Rc hRc hH x v
  have hsingle (u v : ℕ) (huv : u < v) (hv : v ≤ T.horizon) :
      ∀ᵐ z ∂μ,
        (condExp (T.past u) μ (T.hard v) z ≤ C*((v-u : ℕ) : ℝ)^(-(3:ℝ)/2)) ∧
        (condExp (T.past u) μ (T.soft v) z ≤ C*((v-u : ℕ) : ℝ)^(-(3:ℝ)/2)) := by
    have hnHard : ∀ᵐ z ∂μ, 0 ≤ condExp (T.past u) μ (T.hard v) z :=
      condExp_nonneg (ae_of_all _ fun z => (area_test_bounds hp H R Rc hRc hH x v z).1.1)
    have hnSoft : ∀ᵐ z ∂μ, 0 ≤ condExp (T.past u) μ (T.soft v) z :=
      condExp_nonneg (ae_of_all _ fun z => (area_test_bounds hp H R Rc hRc hH x v z).2.1)
    filter_upwards [hdecay H hH x u v huv hv, hnHard, hnSoft] with z hz hh hs
    exact ⟨by linarith, by linarith⟩
  have hhard := conditional_future_bound μ T.horizon T.past T.hard C hC
    (fun v _ => (hint v).1)
    (fun u v huv hv => (hsingle u v huv hv).mono fun _ hz => hz.1)
  have hsoft := conditional_future_bound μ T.horizon T.past T.soft C hC
    (fun v _ => (hint v).2)
    (fun u v huv hv => (hsingle u v huv hv).mono fun _ hz => hz.2)
  constructor
  · refine ⟨hprob,hB,?_,?_,?_,?_⟩
    · exact fun u v huv _ => area_past_mono H R Rc x huv
    · exact fun u _ => area_past_le H R Rc x u
    · exact fun u _ => ⟨(measurable_area_tests H R Rc x u).1,
        fun z => (area_test_bounds hp H R Rc hRc hH x u z).1⟩
    · exact fun u _ => hhard u
  · refine ⟨hprob,hB,?_,?_,?_,?_⟩
    · exact fun u v huv _ => area_past_mono H R Rc x huv
    · exact fun u _ => area_past_le H R Rc x u
    · exact fun u _ => ⟨(measurable_area_tests H R Rc x u).2,
        fun z => (area_test_bounds hp H R Rc hRc hH x u z).2⟩
    · exact fun u _ => hsoft u

end SFLean.Full.W.RTW056
