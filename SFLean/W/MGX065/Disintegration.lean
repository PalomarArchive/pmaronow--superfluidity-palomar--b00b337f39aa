module

public import SFLean.W.MGX065.Integration
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX065

open SFLean.Full.Defs SFLean.Full.Magnetic

theorem N16DisintegrationStatement_holds :
    SFLean.Full.Magnetic.N16DisintegrationStatement := by
  intro h8 hlaws _ hcell p hp β f
  let μ := Operators.torusLaw p.N p.M
  letI : IsFiniteMeasure μ := torus_finite hlaws p.N p.M
  let q := fun X => ∫ Y, kernel p β X Y * f Y ∂μ
  let u : Hilbert p := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : ℂ)
  have hu : ∀ᵐ X ∂μ, u X = 1 := by
    filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ univ) (c := (1 : ℂ))] with X hX
    simpa only [Set.indicator_univ, Pi.one_apply] using hX
  have hw := weighted_rows h8 hlaws hcell p hp β f u
  have hrow : ∀ᵐ X ∂μ, Integrable (fun Y => kernel p β X Y * f Y) μ := by
    filter_upwards [hw.1, hu] with X hX huX
    simpa only [huX, star_one, one_mul] using hX
  have hq : Integrable q μ := by
    apply hw.2.1.congr
    filter_upwards [hu] with X hX
    simp only [hX, star_one, one_mul]
    rfl
  have ht : Integrable (fun X => transition p β.val f X) μ :=
    (Lp.memLp (transition p β.val f)).integrable (by norm_num)
  have heq : (fun X => transition p β.val f X) =ᵐ[μ] q := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ ht hq
    intro s hs hfinite
    let g : Hilbert p := indicatorConstLp 2 hs hfinite.ne (1 : ℂ)
    have htest := (weighted_rows h8 hlaws hcell p hp β f g).2.2
    have hg : (fun X => star (g X) * q X) =ᵐ[μ] s.indicator q := by
      filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hs)
        (hμs := hfinite.ne) (c := (1 : ℂ))]
        with X hX
      change g X = s.indicator (fun _ => (1 : ℂ)) X at hX
      rw [hX]
      by_cases hx : X ∈ s <;> simp [hx]
    calc
      (∫ X in s, transition p β.val f X ∂μ) = inner ℂ g (transition p β.val f) :=
        (L2.inner_indicatorConstLp_one hs hfinite.ne _).symm
      _ = ∫ X, star (g X) * q X ∂μ := htest
      _ = ∫ X in s, q X ∂μ := by
        rw [integral_congr_ae hg, integral_indicator hs]
  filter_upwards [hrow, heq] with X hX hEq
  refine ⟨hX.integrableOn, hEq.trans ?_⟩
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun Y hY => by
    rw [kernel_eq_zero_off_domain p β X Y (Or.inr hY), zero_mul])).symm

end SFLean.Full.W.MGX065
