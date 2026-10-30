module

public import SFLean.W.CC01.CFK.ZeroContinuity
public import OAI.Analysis.HardSphere.Geometry.AllowedProjection

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.CC01.CFK

open SFLean.Full.Contrib.CC01.CFK

attribute [local instance] formComplete

theorem clampedContinuity_holds : ContainerClampedContinuityStatement :=
  clampedContinuity_of_zero zeroContinuity_holds

theorem laplace_norm_le (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (f : containerSpace N U a) :
    ‖OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f‖ ≤ ‖f‖ :=
  OAI.HardSphere.semigroupLaplace_norm_le _
    (clampedContinuity_holds N hN U a hU hb ha hne) (transition_contraction N U a hU hb) f

theorem laplace_difference_tendsto (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (f : containerSpace N U a) :
    let L := OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f
    Tendsto (fun h : ℝ => (h⁻¹ : ℂ) • (L - transition N U a hU hb h L))
      (𝓝[>] 0) (𝓝 (f - L)) := by
  simpa only [transition_zero, one_apply_eq_self] using
    OAI.HardSphere.semigroupLaplace_difference_tendsto_complex (transition N U a hU hb)
      (transition_add N U a hU hb) (clampedContinuity_holds N hN U a hU hb ha hne)
      (transition_contraction N U a hU hb) f

theorem laplace_norm_sub_le (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (f : containerSpace N U a)
    (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    let L := OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f
    ‖L - transition N U a hU hb h L‖ ≤ (2 * Real.exp 1) * h * ‖f‖ :=
  OAI.HardSphere.semigroupLaplace_norm_sub_le _ (transition_add N U a hU hb)
    (clampedContinuity_holds N hN U a hU hb ha hne)
    (transition_contraction N U a hU hb) f hh hh1

theorem laplace_defect_bound (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (f : containerSpace N U a)
    (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    let L := OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f
    ‖L‖ ^ 2 - (inner ℂ L (transition N U a hU hb h L)).re ≤
      (2 * Real.exp 1) * h * ‖f‖ ^ 2 := by
  dsimp only
  let L := OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f
  have hi := re_inner_le_norm (𝕜 := ℂ) L (L - transition N U a hU hb h L)
  change (inner ℂ L (L - transition N U a hU hb h L)).re ≤ _ at hi
  have hs : (inner ℂ L L).re = ‖L‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) L).symm
  rw [inner_sub_right, Complex.sub_re, hs] at hi
  exact hi.trans ((mul_le_mul (laplace_norm_le N hN U a hU hb ha hne f)
    (laplace_norm_sub_le N hN U a hU hb ha hne f h hh hh1)
    (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))

theorem laplace_lift_of_bounded_approximants (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (f : containerSpace N U a)
    (u : ℕ → formSubmodule N U a) (C : ℝ) (hbound : ∀ n, ‖u n‖ ≤ C)
    (hlim : Tendsto (fun n => formEmbedding N U a (u n)) atTop
      (𝓝 (OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f))) :
    ∃ v : formSubmodule N U a,
      formEmbedding N U a v = OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f := by
  obtain ⟨v, _, hv⟩ := OAI.HardSphere.exists_bounded_lift_of_tendsto
    (formEmbedding N U a) u hbound hlim
  exact ⟨v, hv⟩

end SFLean.Full.W.CC01.CFK
