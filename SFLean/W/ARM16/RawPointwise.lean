module

public import SFLean.W.ARM16.MinimumGradient

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.ARM16

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW036

theorem head_direction {j : ℕ} (g : Geometry) (w : Orbital) (hw : orbitalValid g w)
    (Y : Config (j+1)) (p : Direction (j+1)) :
    realDirection (fun Z : Config (j+1) => w.value (Z 0)) p Y =
      if p.1 = 0 then fderiv ℝ w.value (Y 0) (Pi.single p.2 1) else 0 := by
  have hd := ((hw.1.differentiable (by simp)).differentiableAt.hasFDerivAt.comp Y
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j+1) => Point) 0).hasFDerivAt).fderiv
  change fderiv ℝ (fun Z : Config (j+1) => w.value (Z 0)) Y =
    fderiv ℝ w.value (Y 0) ∘L (ContinuousLinearMap.proj 0) at hd
  unfold realDirection
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  by_cases hp : p.1 = 0
  · simp [hp]
  · simp [hp, Ne.symm hp]

theorem head_gradient_sum {j : ℕ} (g : Geometry) (w : Orbital) (hw : orbitalValid g w)
    (Y : Config (j+1)) :
    (∑ p : Direction (j+1), realDirection (fun Z : Config (j+1) => w.value (Z 0)) p Y ^2) =
      orbitalGradient w (Y 0) := by
  simp_rw [head_direction g w hw]
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp [orbitalGradient, Real.norm_eq_abs, sq_abs]

theorem raw_gradient_pointwise {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.torus L) w)
    (Y : Config (j+1)) (hm : DifferentiableAt ℝ (minFunction L r) Y)
    (hi : ∀ i : Fin j, DifferentiableAt ℝ (singleCutoff L r i) Y) :
    (∑ p : Direction (j+1), realDirection (rawFunction L r w) p Y ^2) ≤
      2*orbitalGradient w (Y 0)+(8*w.bound/r^2)*nearCount L r w (Fin.tail Y) (Y 0) := by
  have hh : DifferentiableAt ℝ (fun Z : Config (j+1) => w.value (Z 0)) Y :=
    (hw.1.differentiable (by simp)).differentiableAt.comp Y (differentiableAt_apply 0 Y)
  have he (p : Direction (j+1)) : realDirection (rawFunction L r w) p Y =
      w.value (Y 0)*realDirection (minFunction L r) p Y +
        minFunction L r Y*realDirection (fun Z : Config (j+1) => w.value (Z 0)) p Y := by
    unfold realDirection
    change fderiv ℝ (fun Z : Config (j+1) => w.value (Z 0)*minFunction L r Z) Y _ = _
    rw [fderiv_fun_mul hh hm]
    rfl
  have hsum : (∑ p : Direction (j+1), realDirection (rawFunction L r w) p Y ^2) ≤
      2*w.value (Y 0)^2*(∑ p : Direction (j+1), realDirection (minFunction L r) p Y ^2) +
        2*minFunction L r Y^2*
          (∑ p : Direction (j+1), realDirection (fun Z : Config (j+1) => w.value (Z 0)) p Y ^2) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    rw [he]
    nlinarith [sq_nonneg (w.value (Y 0)*realDirection (minFunction L r) p Y -
      minFunction L r Y*realDirection (fun Z : Config (j+1) => w.value (Z 0)) p Y)]
  rw [head_gradient_sum (.torus L) w hw] at hsum
  have hmin : minFunction L r Y ^2 ≤ 1 := by
    have hl := minimumCutoff_nonneg (.torus L) r (Fin.tail Y) (Y 0)
    have hu := minimumCutoff_le_one (.torus L) r (Fin.tail Y) (Y 0)
    change 0 ≤ minFunction L r Y at hl
    change minFunction L r Y ≤ 1 at hu
    nlinarith
  have hg : 0 ≤ orbitalGradient w (Y 0) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left (weighted_minimum_gradient L hr w hw Y hm hi)
    (show (0 : ℝ) ≤ 2 by norm_num)
  have h2 := mul_le_mul_of_nonneg_right hmin (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hg)
  have hfinal : 2*w.value (Y 0)^2*(∑ p : Direction (j+1), realDirection (minFunction L r) p Y ^2) +
      2*minFunction L r Y^2*orbitalGradient w (Y 0) ≤
        2*orbitalGradient w (Y 0)+(8*w.bound/r^2)*nearCount L r w (Fin.tail Y) (Y 0) := by
    convert add_le_add h1 h2 using 1 <;> ring
  exact hsum.trans hfinal

end SFLean.Full.W.ARM16
