module

public import SFLean.Full.Contrib.AMM24.HalfKernel

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.AMM24

open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (Start)

theorem application_delta_pos (a : Application) :
    0 < delta (SFLean.Full.Contrib.SUPT.native a.q) := by
  change 0 < 2 * a.q.t.val
  exact mul_pos (by norm_num) a.q.t.property

theorem totalColorLog_eq (a : Application) (X : Start a.q.N) :
    totalColorLog a.pathJob.geometry X =
      ∑ i, colorNormalization a.k (SFLean.Full.Contrib.SUPT.native a.q)
        a.E a.lam (sites a.q a.A) a.nstar (X i) := by
  unfold totalColorLog
  apply Finset.sum_congr rfl
  intro i _
  simp only [colorLog, colorWeight, SFLean.Full.Fix2.SAND.PathJob.geometry,
    Application.pathJob, colorNormalization]
  congr 3
  exact Fin.sum_univ_eq_sum_range (fun n =>
    eta a.k (SFLean.Full.Contrib.SUPT.native a.q) a.E a.lam n *
      cutoff (SFLean.Full.Contrib.SUPT.native a.q).geometry (sites a.q a.A) n (X i) ^ 2)
    (a.nstar + 1)

theorem field_sum_eq (a : Application) (X : Start a.q.N) :
    (∑ i, field a (X i)) =
      (2 / delta (SFLean.Full.Contrib.SUPT.native a.q)) *
        totalColorLog a.pathJob.geometry X + gradientValue a X := by
  rw [totalColorLog_eq]
  change (∑ i, (2 * colorNormalization a.k (SFLean.Full.Contrib.SUPT.native a.q)
      a.E a.lam (sites a.q a.A) a.nstar (X i) /
        delta (SFLean.Full.Contrib.SUPT.native a.q) +
      3 * ‖fderiv ℝ (colorNormalization a.k (SFLean.Full.Contrib.SUPT.native a.q)
        a.E a.lam (sites a.q a.A) a.nstar) (X i)‖ ^ 2)) = _
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [ne_of_gt (application_delta_pos a)]

theorem fieldOperator_formula (a : Application) (M : ColorMaps a)
    (hM : MapsLinked a M) (G : Colored a →L[ℂ] Colored a)
    (hG : GradientLinked a G) (f : Colored a)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    ∀ᵐ X ∂(a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ)),
      ((colorInclusion a)
        (fieldOperator M.A G (delta (SFLean.Full.Contrib.SUPT.native a.q)) f) σ) X =
        ((∑ i, field a (X i) : ℝ) : ℂ) * ((colorInclusion a) f σ) X := by
  let c : ℂ := (2 / delta (SFLean.Full.Contrib.SUPT.native a.q) : ℝ)
  have hop : (colorInclusion a)
      (fieldOperator M.A G (delta (SFLean.Full.Contrib.SUPT.native a.q)) f) σ =
      c • ((colorInclusion a) (M.A f) σ) + ((colorInclusion a) (G f) σ) := by
    rfl
  filter_upwards [hM.2.2.2.2 f σ, hG.2 f σ,
    Lp.coeFn_add (c • ((colorInclusion a) (M.A f) σ)) ((colorInclusion a) (G f) σ),
    Lp.coeFn_smul c ((colorInclusion a) (M.A f) σ)] with X hA hgrad hadd hsmul
  rw [hop, hadd]
  simp only [Pi.add_apply]
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hA, hgrad]
  calc
    _ = (((2 / delta (SFLean.Full.Contrib.SUPT.native a.q)) *
        totalColorLog a.pathJob.geometry X + gradientValue a X : ℝ) : ℂ) *
        ((colorInclusion a) f σ) X := by
      dsimp only [c]
      push_cast
      ring
    _ = _ := congrArg (fun z : ℝ => (z : ℂ) * ((colorInclusion a) f σ) X)
      (field_sum_eq a X).symm

end SFLean.Full.W.AMM24
