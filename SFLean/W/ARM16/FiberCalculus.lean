module

public import SFLean.W.ARM16.Differentiability
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.ARM16

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW036

def tailLift (j : ℕ) : Config j →L[ℝ] Config (j+1) :=
  ContinuousLinearMap.pi (Fin.cases 0 (fun i => ContinuousLinearMap.proj i))

theorem tailLift_apply {j : ℕ} (X : Config j) : tailLift j X = Fin.cons 0 X := by
  ext i
  cases i using Fin.cases <;> simp [tailLift]

theorem cons_hasFDerivAt {j : ℕ} (y : Point) (X : Config j) :
    HasFDerivAt (fun Z : Config j => (Fin.cons y Z : Config (j+1))) (tailLift j) X := by
  convert (tailLift j).hasFDerivAt.const_add (Fin.cons y (0 : Config j)) using 1
  funext Z
  ext i
  cases i using Fin.cases <;> simp [tailLift_apply]

def rawFunction {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (Y : Config (j+1)) : ℝ := rawOrbital (.torus L) r w (Fin.tail Y) (Y 0)

def normalizedFunction {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (Y : Config (j+1)) : ℝ := normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0)

theorem raw_ae_differentiable {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.torus L) w) :
    ∀ᵐ X ∂configLaw (.torus L) j, ∀ᵐ y ∂pointLaw (.torus L),
      DifferentiableAt ℝ (rawFunction L r w) (Fin.cons y X) := by
  obtain ⟨K, hK⟩ := minimum_lipschitz (j := j) L hr
  apply ae_cons L
  filter_upwards [ae_differentiable L hK] with Y hY
  exact ((hw.1.differentiable (by simp)).differentiableAt.comp Y
    (differentiableAt_apply 0 Y)).mul hY

theorem raw_sq_lipschitz {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (w : Orbital) :
    ∃ K : ℝ≥0, ∀ y : Point, LipschitzWith
      (K*‖w.value y^2‖₊) (fun X : Config j => rawOrbital (.torus L) r w X y ^2) := by
  obtain ⟨K, hK⟩ := minimum_lipschitz (j := j) L hr
  refine ⟨2*K, fun y => LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
  let a := minimumCutoff (.torus L) r X y
  let b := minimumCutoff (.torus L) r Y y
  have ha : 0 ≤ a ∧ a ≤ 1 :=
    ⟨minimumCutoff_nonneg _ _ _ _, minimumCutoff_le_one _ _ _ _⟩
  have hb : 0 ≤ b ∧ b ≤ 1 :=
    ⟨minimumCutoff_nonneg _ _ _ _, minimumCutoff_le_one _ _ _ _⟩
  have hd : |a-b| ≤ (K : ℝ)*dist X Y := by
    simpa only [Function.comp_def, Fin.tail_cons, Fin.cons_zero, mul_one, Real.dist_eq, a, b]
      using (hK.comp (cons_lipschitz y)).dist_le_mul X Y
  change |(w.value y*a)^2-(w.value y*b)^2| ≤ _
  rw [mul_pow, mul_pow, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _),
    sq_sub_sq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a+b)]
  have hs : (a+b)*|a-b| ≤ 2*((K : ℝ)*dist X Y) := by
    calc
      (a+b)*|a-b| ≤ 2*|a-b| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg (w.value y))
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (w.value y)), mul_assoc, mul_comm, mul_left_comm] using hh

theorem fiberMass_fderiv {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.torus L) w) :
    ∀ᵐ X ∂configLaw (.torus L) j,
      Integrable (fun y => fderiv ℝ (fun Z : Config j =>
        rawOrbital (.torus L) r w Z y ^2) X) (pointLaw (.torus L)) ∧
      HasFDerivAt (fiberMass (.torus L) r w)
        (∫ y, fderiv ℝ (fun Z : Config j => rawOrbital (.torus L) r w Z y ^2) X
          ∂pointLaw (.torus L)) X := by
  obtain ⟨K, hK⟩ := raw_sq_lipschitz (j := j) L hr w
  filter_upwards [raw_ae_differentiable L hr w hw] with X hX
  have hc : Continuous (fun p : Point × Config j => rawOrbital (.torus L) r w p.2 p.1 ^2) :=
    ((continuous_rawOrbital (.torus L) r w hw.1.continuous).comp continuous_swap).pow 2
  have hm : Measurable (fun y : Point => fderiv ℝ
      (fun Z : Config j => rawOrbital (.torus L) r w Z y ^2) X) :=
    (measurable_fderiv_with_param ℝ
      (f := fun y : Point => fun Z : Config j => rawOrbital (.torus L) r w Z y ^2) hc).comp
        (measurable_id.prodMk measurable_const)
  apply hasFDerivAt_integral_of_dominated_loc_of_lip'
    (s := univ) (bound := fun y => (K : ℝ)*w.value y^2) (by simp)
  · intro Z _
    exact (rawOrbital_sq_integrable _ _ _ hw Z).aestronglyMeasurable
  · exact rawOrbital_sq_integrable _ _ _ hw X
  · exact hm.aestronglyMeasurable
  · apply Eventually.of_forall
    intro y Z _
    simpa only [dist_eq_norm, coe_nnnorm, NNReal.coe_mul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (w.value y))] using (hK y).dist_le_mul Z X
  · exact hw.2.2.1.const_mul K
  · filter_upwards [hX] with y hy
    exact ((hy.comp X (cons_hasFDerivAt y X).differentiableAt).pow 2).hasFDerivAt

theorem fiberMass_direction {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.torus L) w) :
    ∀ᵐ X ∂configLaw (.torus L) j, ∀ p : Direction j,
      fderiv ℝ (fiberMass (.torus L) r w) X (Pi.single p.1 (Pi.single p.2 1)) =
        2*∫ y, rawOrbital (.torus L) r w X y *
          fderiv ℝ (rawFunction L r w) (Fin.cons y X)
            (Pi.single p.1.succ (Pi.single p.2 1)) ∂pointLaw (.torus L) := by
  filter_upwards [fiberMass_fderiv L hr w hw, raw_ae_differentiable L hr w hw] with X hm hX
  intro p
  rw [hm.2.fderiv, ContinuousLinearMap.integral_apply hm.1, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hX] with y hy
  have hc := hy.hasFDerivAt.comp X (cons_hasFDerivAt y X)
  have hs := (hc.pow 2).fderiv
  change fderiv ℝ (fun Z : Config j => rawOrbital (.torus L) r w Z y ^2) X = _ at hs
  rw [hs]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  have he : tailLift j (Pi.single p.1 (Pi.single p.2 1)) =
      Pi.single p.1.succ (Pi.single p.2 1) := by
    ext i
    cases i using Fin.cases <;> simp [tailLift_apply, Pi.single_apply]
  rw [he]
  simp [rawFunction, mul_assoc]

end SFLean.Full.W.ARM16
