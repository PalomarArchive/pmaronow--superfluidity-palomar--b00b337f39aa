module

public import SFLean.W.FKW3.TransitionLimit

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.FKW3

open SFLean.Full.Contrib.FKP SFLean.Full.W.CC01.CFK

theorem embedded_laplace_eq_integral (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (f : containerSpace N U a) :
    (OAI.HardSphere.semigroupLaplace (E := containerSpace N U a)
      (transition N U a hU hb) f : ContainerL2 N) =
      ∫ t in Ioi (0 : ℝ), (containerSpace N U a).subtypeL
        (OAI.HardSphere.laplaceIntegrand (transition N U a hU hb) f t) ∂realLebesgue := by
  exact ((containerSpace N U a).subtypeL.integral_comp_comm
    (laplace_integrable zeroContinuity_holds N hN U a hU hb ha hne f)).symm

/-- Strong convergence of the defined projected inner killed Laplace vectors. -/
theorem ContainerInnerLaplaceConvergenceStatement_holds :
    SFLean.Full.Contrib.FKP.ContainerInnerLaplaceConvergenceStatement := by
  intro N hN U a hU hb ha hne V b hE f
  let F (n : ℕ) (t : ℝ) : ContainerL2 N := (containerSpace N (V n) (b n)).subtypeL
    (OAI.HardSphere.laplaceIntegrand
      (transition N (V n) (b n) (hE.1 n).1 (hE.1 n).2.1)
        (projectInput N (V n) (b n) (f : ContainerL2 N)) t)
  let G (t : ℝ) : ContainerL2 N := (containerSpace N U a).subtypeL
    (OAI.HardSphere.laplaceIntegrand (transition N U a hU hb) f t)
  have hFi (n : ℕ) : IntegrableOn (F n) (Ioi (0 : ℝ)) realLebesgue :=
    (containerSpace N (V n) (b n)).subtypeL.integrable_comp
      (laplace_integrable zeroContinuity_holds N hN (V n) (b n) (hE.1 n).1
        (hE.1 n).2.1 (hE.1 n).2.2.1 (hE.1 n).2.2.2.1 _)
  have hbound (n : ℕ) (t : ℝ) : ‖F n t‖ ≤ Real.exp (-t) * ‖f‖ := by
    change ‖Real.exp (-t) • innerTransition N (V n) (b n) (hE.1 n).1
      (hE.1 n).2.1 (max 0 t) (f : ContainerL2 N)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (innerTransition_contraction N (V n) (b n) (hE.1 n).1 (hE.1 n).2.1 _ _)
      (Real.exp_nonneg _)
  have hlim : ∀ᵐ t ∂realLebesgue.restrict (Ioi (0 : ℝ)),
      Tendsto (fun n => F n t) atTop (𝓝 (G t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change Tendsto (fun n => Real.exp (-t) • innerTransition N (V n) (b n)
      (hE.1 n).1 (hE.1 n).2.1 (max 0 t) (f : ContainerL2 N)) atTop
        (𝓝 (Real.exp (-t) • (transition N U a hU hb (max 0 t) f : ContainerL2 N)))
    exact (innerTransition_tendsto hU hb hE (max 0 t)
      (lt_of_lt_of_le ht (le_max_right _ _)) f).const_smul _
  have hconv := tendsto_integral_of_dominated_convergence
    (μ := realLebesgue.restrict (Ioi (0 : ℝ))) (F := F) (f := G)
    (fun t => Real.exp (-t) * ‖f‖)
    (fun n => (hFi n).aestronglyMeasurable)
    ((integrableOn_exp_neg_Ioi (0 : ℝ)).mul_const ‖f‖)
    (fun n => Eventually.of_forall (hbound n)) hlim
  have he (n : ℕ) : innerLaplace N (V n) (b n) (hE.1 n).1 (hE.1 n).2.1
      (f : ContainerL2 N) = ∫ t in Ioi (0 : ℝ), F n t ∂realLebesgue :=
    embedded_laplace_eq_integral N hN (V n) (b n) (hE.1 n).1 (hE.1 n).2.1
      (hE.1 n).2.2.1 (hE.1 n).2.2.2.1 _
  have heG : (∫ t in Ioi (0 : ℝ), G t ∂realLebesgue) =
      (OAI.HardSphere.semigroupLaplace (E := containerSpace N U a)
        (transition N U a hU hb) f : ContainerL2 N) :=
    (embedded_laplace_eq_integral N hN U a hU hb ha hne f).symm
  rw [heG] at hconv
  simpa only [← he] using hconv

end SFLean.Full.W.FKW3
