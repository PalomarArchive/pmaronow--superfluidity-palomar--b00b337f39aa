module

public import SFLean.W.F2LTO006.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.W.F2LTO006
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem CrossedMidpointLowerStatementV2_holds :
    SFLean.Full.Fix2.LTOR.CrossedMidpointLowerStatementV2 := by
  intro hcross hr hm hb hkernel p hp E hE i hi k hk hn j hj l hl ha ha'
  let B := targetBoxV2 p (anchor p E i) (anchor p E k)
  let A := {u : R3 | ENNReal.ofReal (0.9 : ℝ) ≤ pMinusV2 p E i u ∧
    ENNReal.ofReal (0.9 : ℝ) ≤ pPlusV2 p E l u}
  let S := A ∩ B
  let g : ℝ := (4*Real.pi*p.t.val)^(-3/2 : ℝ)*Real.exp (-100/p.t.val)
  let c : ℝ≥0∞ := ENNReal.ofReal g * ENNReal.ofReal g *
    ENNReal.ofReal (0.9 : ℝ) * ENNReal.ofReal (0.9 : ℝ)
  let f : R3 → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (heatDensity p.t
      (u-nearestLift p (cellCenter p (anchor p E i)) (E.1.1 i))) *
    ENNReal.ofReal (heatDensity p.t (nearestLift p u (E.1.2 l)-u)) *
    pMinusV2 p E i u * pPlusV2 p E l u
  have hminus : Measurable (pMinusV2 p E i) := by
    change Measurable ((fun z : Exposed p × R3 => pMinusV2 p z.1 i z.2) ∘
      (fun u : R3 => (E,u)))
    exact (hm hb hkernel p hp i l).1.comp (measurable_const.prodMk measurable_id)
  have hplus : Measurable (pPlusV2 p E l) := by
    change Measurable ((fun z : Exposed p × R3 => pPlusV2 p z.1 l z.2) ∘
      (fun u : R3 => (E,u)))
    exact (hm hb hkernel p hp i l).2.comp (measurable_const.prodMk measurable_id)
  have hA : MeasurableSet A := (measurableSet_le measurable_const hminus).inter
    (measurableSet_le measurable_const hplus)
  have hS : MeasurableSet S := hA.inter (measurable_box _)
  have hmass : ENNReal.ofReal (0.98 : ℝ) ≤ euclideanLebesgue S := by
    have hh := hcross hr hm hb hkernel p hp E hE i hi k hk hn j hj l hl ha ha'
    rw [Measure.restrict_apply hA] at hh
    exact hh
  have hgeometry (u : R3) (hu : u ∈ S) :
      u ∈ Metric.closedBall (cellCenter p (anchor p E i)) 400 ∧
        ‖u-nearestLift p (cellCenter p (anchor p E i)) (E.1.1 i)‖ ≤ 20 :=
    target_geometry p hp.2.2.1 _ _ hn _ (hE.2.2 i hi) u hu.2
  have hpoint (u : R3) (hu : u ∈ S) : c ≤ f u := by
    have hterminal : ‖nearestLift p u (E.1.2 l)-u‖ ≤ 20 := by
      by_contra hnot
      have hz : pPlusV2 p E l u = 0 := by simp only [pPlusV2, ite_eq_right hnot]
      have hh := hu.1.2
      rw [hz] at hh
      norm_num at hh
    exact mul_le_mul' (mul_le_mul' (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (heat_lower p.t _ (hgeometry u hu).2))
      (ENNReal.ofReal_le_ofReal (heat_lower p.t _ hterminal))) hu.1.1) hu.1.2
  have ht := p.t.property
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hc : ENNReal.ofReal (zminus p) = c * ENNReal.ofReal (0.98 : ℝ) := by
    dsimp [zminus, c, g]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by positivity)]
    ring
  rw [hc]
  change c * ENNReal.ofReal (0.98 : ℝ) ≤
    ∫⁻ u in Metric.closedBall (cellCenter p (anchor p E i)) 400, f u ∂euclideanLebesgue
  calc
    _ ≤ c * euclideanLebesgue S := mul_le_mul' le_rfl hmass
    _ = ∫⁻ _u in S, c ∂euclideanLebesgue := (setLIntegral_const S c).symm
    _ ≤ ∫⁻ u in S, f u ∂euclideanLebesgue := setLIntegral_mono' hS hpoint
    _ ≤ _ := lintegral_mono_set fun u hu => (hgeometry u hu).1

end SFLean.Full.W.F2LTO006
