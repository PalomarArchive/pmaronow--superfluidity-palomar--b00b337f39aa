module

public import SFLean.W.CC01.CFK.CoreLaplace
public import SFLean.W.CC01.CFK.Laplace

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped Topology

namespace SFLean.Full.W.CC01.CFK

open SFLean.Full.Contrib.CC01.CFK

attribute [local instance] formComplete

theorem laplace_sub (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (f g : containerSpace N U a) :
    OAI.HardSphere.semigroupLaplace (transition N U a hU hb) (f - g) =
      OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f -
        OAI.HardSphere.semigroupLaplace (transition N U a hU hb) g := by
  unfold OAI.HardSphere.semigroupLaplace
  have he : OAI.HardSphere.laplaceIntegrand (transition N U a hU hb) (f - g) =
      fun t => OAI.HardSphere.laplaceIntegrand (transition N U a hU hb) f t -
        OAI.HardSphere.laplaceIntegrand (transition N U a hU hb) g t := by
    funext t
    simp only [OAI.HardSphere.laplaceIntegrand, map_sub, smul_sub]
  rw [he]
  exact integral_sub (laplace_integrable zeroContinuity_holds N hN U a hU hb ha hne f)
    (laplace_integrable zeroContinuity_holds N hN U a hU hb ha hne g)

theorem laplace_lipschitz (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) :
    LipschitzWith 1 (OAI.HardSphere.semigroupLaplace (transition N U a hU hb)) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  rw [← laplace_sub N hN U a hU hb ha hne]
  exact laplace_norm_le N hN U a hU hb ha hne (f - g)

theorem laplace_eq_resolvent_of_lift (hgen : ContainerSmoothWeakGeneratorStatement)
    (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (f : containerSpace N U a)
    (u : formSubmodule N U a)
    (hu : formEmbedding N U a u = OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f) :
    OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f = formResolvent N U a f := by
  have he : u = (formEmbedding N U a).adjoint f := by
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, form_inner]
    exact (add_comm _ _).trans (laplace_variational_of_lift hgen N hN U a hU hb ha hne f u hu v)
  rw [← hu, he]
  rfl

theorem coreLaplaceLift_of_lift (hlift : ContainerLaplaceLiftStatement) :
    ContainerCoreLaplaceLiftStatement := by
  intro N hN U a hU hb ha hne v _
  exact hlift N hN U a hU hb ha hne (formEmbedding N U a v)

theorem laplaceResolvent_of_coreLift_and_weakGenerator
    (hlift : ContainerCoreLaplaceLiftStatement) (hgen : ContainerSmoothWeakGeneratorStatement) :
    ContainerLaplaceResolventStatement := by
  intro N hN U a hU hb ha hne f
  let Q := formSubmodule N U a
  let J := formEmbedding N U a
  let F := OAI.HardSphere.semigroupLaplace (transition N U a hU hb)
  let R := formResolvent N U a
  let T : Set Q := {v | (v : ContainerJet N) ∈ containerSmoothJets N U a}
  have hF : Continuous F := (laplace_lipschitz N hN U a hU hb ha hne).continuous
  have hclosed : IsClosed {f | F f = R f} := isClosed_eq hF R.continuous
  have hQclosed : IsClosed {v : Q | F (J v) = R (J v)} :=
    isClosed_eq (hF.comp J.continuous) (R.continuous.comp J.continuous)
  have hcore : T ⊆ {v : Q | F (J v) = R (J v)} := by
    intro v hv
    obtain ⟨u, hu⟩ := hlift N hN U a hU hb ha hne v hv
    exact laplace_eq_resolvent_of_lift hgen N hN U a hU hb ha hne (J v) u hu
  have hQ (v : Q) : F (J v) = R (J v) :=
    hQclosed.closure_subset_iff.mpr hcore (smooth_form_dense N U a v)
  exact hclosed.closure_subset_iff.mpr (range_subset_iff.mpr hQ) (formEmbedding_dense N U a f)

theorem laplaceWeak_of_coreLift_and_weakGenerator
    (hlift : ContainerCoreLaplaceLiftStatement) (hgen : ContainerSmoothWeakGeneratorStatement) :
    ContainerLaplaceWeakStatement :=
  laplaceWeak_of_resolvent (laplaceResolvent_of_coreLift_and_weakGenerator hlift hgen)

end SFLean.Full.W.CC01.CFK
