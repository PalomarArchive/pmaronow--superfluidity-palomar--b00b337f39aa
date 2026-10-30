module

public import SFLean.Full.Contrib.CMM24.HalfKernel

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.CMM24

open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (Start)

theorem application_delta_pos (a : Application) (ha : a.Valid) :
    0 < delta a.q := by
  change 0 < 2 * a.q.t
  exact mul_pos (by norm_num) ha.2.1.2.2.2.2.2.2.1

theorem totalColorLog_eq (a : Application) (X : Start a.q.N) :
    totalColorLog a.geometry X =
      ∑ i, colorNormalization a.constants a.q
        a.event a.lam a.sites a.nstar (X i) := by
  unfold totalColorLog
  apply Finset.sum_congr rfl
  intro i _
  simp only [colorLog, colorWeight, SFLean.Full.Fix2.SAND.PathJob.geometry,
    colorNormalization]
  congr 3
  exact Fin.sum_univ_eq_sum_range (fun n =>
    eta a.constants a.q a.event a.lam n *
      cutoff a.q.geometry a.sites n (X i) ^ 2)
    (a.nstar + 1)

theorem field_sum_eq (a : Application) (ha : a.Valid) (X : Start a.q.N) :
    (∑ i, field a (X i)) =
      (2 / delta a.q) *
        totalColorLog a.geometry X + gradientValue a X := by
  rw [totalColorLog_eq]
  change (∑ i, (2 * colorNormalization a.constants a.q
      a.event a.lam a.sites a.nstar (X i) /
        delta a.q +
      3 * ‖fderiv ℝ (colorNormalization a.constants a.q
        a.event a.lam a.sites a.nstar) (X i)‖ ^ 2)) = _
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [ne_of_gt (application_delta_pos a ha)]

theorem fieldOperator_formula (a : Application) (ha : a.Valid) (M : ColorMaps a)
    (hM : MapsLinked a M) (G : Colored a →L[ℂ] Colored a)
    (hG : GradientLinked a G) (f : Colored a)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    ∀ᵐ X ∂(a.geometry.law.restrict (colorAllowed a.geometry σ)),
      ((colorInclusion a)
        (fieldOperator M.A G (delta a.q) f) σ) X =
        ((∑ i, field a (X i) : ℝ) : ℂ) * ((colorInclusion a) f σ) X := by
  let c : ℂ := (2 / delta a.q : ℝ)
  have hop : (colorInclusion a)
      (fieldOperator M.A G (delta a.q) f) σ =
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
    _ = (((2 / delta a.q) *
        totalColorLog a.geometry X + gradientValue a X : ℝ) : ℂ) *
        ((colorInclusion a) f σ) X := by
      dsimp only [c]
      push_cast
      ring
    _ = _ := congrArg (fun z : ℝ => (z : ℂ) * ((colorInclusion a) f σ) X)
      (field_sum_eq a ha X).symm

end SFLean.Full.W.CMM24
