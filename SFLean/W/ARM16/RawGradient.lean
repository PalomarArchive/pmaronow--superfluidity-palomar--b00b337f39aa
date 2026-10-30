module

public import SFLean.W.ARM16.RawPointwise
public import SFLean.W.ARM16.BallVolume
public import SFLean.Full.Contrib.ARM16.RawGradient

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.ARM16

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW036

theorem near_indicator_integrable (L : OAI.HardSphere.Length) (r : ℝ) (x : Point) :
    Integrable (fun y : Point => if distance (.torus L) y x < 2*r then (1 : ℝ) else 0)
      (pointLaw (.torus L)) := by
  let := torus_point_finite L
  have hm : MeasurableSet {y | distance (.torus L) y x < 2*r} :=
    (isOpen_lt ((continuous_distance (.torus L)).comp
      (continuous_id.prodMk continuous_const)) continuous_const).measurableSet
  exact (integrable_const (1 : ℝ)).indicator hm

theorem nearCount_integrable {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (X : Config j) : Integrable (nearCount L r w X) (pointLaw (.torus L)) := by
  exact integrable_finsetSum _ (fun i _ => near_indicator_integrable L r (X i))

theorem nearCount_integral_le {j : ℕ} (L : OAI.HardSphere.Length) {r : ℝ}
    (hr : 0 < r) (w : Orbital) (X : Config j) :
    (∫ y, nearCount L r w X y ∂pointLaw (.torus L)) ≤
      (localOccupancy (.torus L) r w X : ℝ)*(36*Real.pi*r^3) := by
  unfold nearCount
  rw [integral_finsetSum _ (fun i _ => near_indicator_integrable L r (X i))]
  calc
    _ ≤ ∑ _i ∈ occupied L r w X, 36*Real.pi*r^3 :=
      Finset.sum_le_sum (fun i _ => ball_integral_le L hr (X i))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; rfl

theorem RawGradientEstimateStatement_holds :
    SFLean.Full.Contrib.ARM16.RawGradientEstimateStatement := by
  refine ⟨1000*(1+Real.pi), by nlinarith [Real.pi_pos], ?_⟩
  intro L _hL r w hr hw j k
  filter_upwards [minFunction_ae_differentiable (j := j) L hr] with X hX
  intro hocc
  have hbound : ∀ᵐ y ∂pointLaw (.torus L),
      (∑ p : Direction (j+1), realDirection (rawFunction L r w) p (Fin.cons y X)^2) ≤
        2*orbitalGradient w y+(8*w.bound/r^2)*nearCount L r w X y := by
    filter_upwards [hX] with y hy
    simpa only [Fin.cons_zero, Fin.tail_cons] using
      raw_gradient_pointwise L hr w hw (Fin.cons y X) hy.1 hy.2
  have hdom : Integrable (fun y =>
      2*orbitalGradient w y+(8*w.bound/r^2)*nearCount L r w X y) (pointLaw (.torus L)) :=
    (hw.2.2.2.2.2.2.1.const_mul 2).add
      ((nearCount_integrable L r w X).const_mul (8*w.bound/r^2))
  have hri (p : Direction (j+1)) : Integrable
      (fun y => realDirection (rawFunction L r w) p (Fin.cons y X)^2) (pointLaw (.torus L)) := by
    have hmeas := ((realDirection_measurable (rawFunction L r w) p).comp
      (show Measurable (fun y : Point => (Fin.cons y X : Config (j+1))) from
        (continuous_id.finCons continuous_const).measurable)).pow_const 2
    apply hdom.mono' hmeas.aestronglyMeasurable
    filter_upwards [hbound] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum
      (f := fun q : Direction (j+1) => realDirection (rawFunction L r w) q (Fin.cons y X)^2)
      (fun q _ => sq_nonneg _) (Finset.mem_univ p)).trans hy
  refine ⟨hri, ?_⟩
  change (∑ p : Direction (j+1), ∫ y,
    realDirection (rawFunction L r w) p (Fin.cons y X)^2 ∂pointLaw (.torus L)) ≤ _
  rw [← integral_finsetSum _ (fun p _ => hri p)]
  have hi := integral_mono_ae (integrable_finsetSum _ (fun p _ => hri p)) hdom hbound
  rw [integral_add (hw.2.2.2.2.2.2.1.const_mul 2)
    ((nearCount_integrable L r w X).const_mul (8*w.bound/r^2)),
    integral_const_mul, integral_const_mul] at hi
  have hcost := hw.2.2.2.2.2.2.2
  have hc0 : 0 ≤ w.cost :=
    (integral_nonneg (fun x => Finset.sum_nonneg (fun c _ => sq_nonneg _))).trans hcost
  have hb := hw.2.2.2.2.1
  have hk : 0 ≤ k := (Nat.cast_nonneg _).trans hocc
  have hvol := (nearCount_integral_le L hr w X).trans
    (mul_le_mul_of_nonneg_right hocc (by positivity : 0 ≤ 36*Real.pi*r^3))
  have hcoeff : 0 ≤ 8*w.bound/r^2 := by positivity
  have hgeom : (8*w.bound/r^2)*(k*(36*Real.pi*r^3)) = 288*Real.pi*(w.bound*k*r) := by
    field_simp
    ring
  have hterm := mul_le_mul_of_nonneg_left hvol hcoeff
  rw [hgeom] at hterm
  have hkin := mul_le_mul_of_nonneg_left hcost (show (0 : ℝ) ≤ 2 by norm_num)
  have hc : 0 ≤ w.bound*k*r := by positivity
  nlinarith [mul_nonneg Real.pi_pos.le hc0, mul_nonneg Real.pi_pos.le hc]

end SFLean.Full.W.ARM16
