module

public import SFLean.W.FRONT202O.ContainerCarrier
public import SFLean.W.RELNC.S01
public import SFLean.W.CC01.CFK.Assembly

@[expose] public section

/-! The fixed local heat on a container region equals the CC01 killed-bridge
transition of `U ∩ O`, transported to the native coordinates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FRONT202O
open SFLean.Full.Thermal.Energy
open SFLean.Full.Operators (physicalSpace scalar containerFormDomain containerSmoothJets
  containerAllowed ContainerJet ContainerL2 containerSpace)
open SFLean.Full.W.THW007 SFLean.Full.W.RESID320 SFLean.Full.W.RESID413S

/-- The local carrier of the container geometry. -/
abbrev LocalCarrier (U O : Set Point) :=
  physicalSpace (localHilbertForm (.container U) O : Set (HilbertJet (.container U) 1))

/-- The CC01 transition conjugated to the local carrier. -/
def localTransition (U O : Set Point) (hU : IsOpen (regionR3 (U ∩ O)))
    (hb : Bornology.IsBounded (regionR3 (U ∩ O))) (t : ℝ) :
    LocalCarrier U O →L[ℂ] LocalCarrier U O :=
  ((localCarrierEquiv U O).symm.toContinuousLinearEquiv :
      containerSpace 1 (regionR3 (U ∩ O)) 1 →L[ℂ] LocalCarrier U O).comp
    ((CC01.CFK.transition 1 (regionR3 (U ∩ O)) 1 hU hb t).comp
      ((localCarrierEquiv U O).toContinuousLinearEquiv :
        LocalCarrier U O →L[ℂ] containerSpace 1 (regionR3 (U ∩ O)) 1))

theorem localTransition_apply (U O : Set Point) (hU : IsOpen (regionR3 (U ∩ O)))
    (hb : Bornology.IsBounded (regionR3 (U ∩ O))) (t : ℝ) (f : LocalCarrier U O) :
    localTransition U O hU hb t f =
      (localCarrierEquiv U O).symm
        (CC01.CFK.transition 1 (regionR3 (U ∩ O)) 1 hU hb t (localCarrierEquiv U O f)) :=
  rfl

theorem regionR3_allowed_nonempty {V : Set Point} (hV : V.Nonempty) :
    (containerAllowed 1 (regionR3 V) 1).Nonempty := by
  obtain ⟨x, hx⟩ := hV
  refine ⟨(CFD04.coordinates 1).symm (fun _ => x), ?_, ?_⟩
  · intro j
    exact hx
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

theorem localTransition_eq_localHeat (U O : Set Point) (hU : IsOpen (regionR3 (U ∩ O)))
    (hb : Bornology.IsBounded (regionR3 (U ∩ O))) (hne : (U ∩ O).Nonempty)
    (t : ℝ) (ht : 0 < t) :
    localTransition U O hU hb t = localHeat (.container U) O t := by
  let e := localCarrierEquiv U O
  let U' := regionR3 (U ∩ O)
  let T := CC01.CFK.transition 1 U' 1 hU hb
  have hne' := regionR3_allowed_nonempty hne
  rcases subsingleton_or_nontrivial (LocalCarrier U O) with hs | hn
  · exact ContinuousLinearMap.ext fun f => Subsingleton.elim _ _
  have hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → localTransition U O hU hb (s + t) =
      (localTransition U O hU hb s).comp (localTransition U O hU hb t) := by
    intro s t hs ht
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, localTransition_apply,
      LinearIsometryEquiv.apply_symm_apply]
    rw [CC01.CFK.transition_add 1 U' 1 hU hb s t hs ht, ContinuousLinearMap.comp_apply]
  have hc : ∀ f, Continuous (fun t : ℝ => localTransition U O hU hb (max 0 t) f) := by
    intro f
    simp only [localTransition_apply]
    exact e.symm.continuous.comp
      (CC01.CFK.clampedContinuity_of_zero CC01.CFK.zeroContinuity_holds 1 one_pos U' 1
        hU hb one_pos hne' (e f))
  have hnorm : ∀ t : ℝ, 0 ≤ t → ∀ f, ‖localTransition U O hU hb t f‖ ≤ ‖f‖ := by
    intro t ht f
    rw [localTransition_apply, LinearIsometryEquiv.norm_map]
    calc _ ≤ ‖e f‖ := CC01.CFK.transition_contraction 1 U' 1 hU hb t ht (e f)
      _ = ‖f‖ := LinearIsometryEquiv.norm_map _ _
  have hself : ∀ t : ℝ, IsSelfAdjoint (localTransition U O hU hb t) := by
    intro t
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f g
    have hT := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (CC01.CFK.transition_selfAdjoint 1 U' 1 hU hb t)
    change inner ℂ (e.symm (T t (e f))) g = inner ℂ f (e.symm (T t (e g)))
    rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
    have hT' : inner ℂ (T t (e f)) (e g) = inner ℂ (e f) (T t (e g)) := hT (e f) (e g)
    rw [hT', LinearIsometryEquiv.inner_map_eq_flip]
  have hR : ∀ f, OAI.HardSphere.semigroupLaplace (localTransition U O hU hb) f =
      localResolvent (.container U) O f := by
    intro f
    have hL := FKP.laplaceResolvent_of_free_and_inner FKW1.FreeGaussianGraphLiftStatement_holds
      FKW2.ContainerFreeIncrementComparisonStatement_holds
      FKP.ContainerInnerExhaustionStatement_holds
      FKW3.ContainerInnerLaplaceConvergenceStatement_holds 1 one_pos U' 1 hU hb one_pos hne' (e f)
    have hint : OAI.HardSphere.semigroupLaplace (localTransition U O hU hb) f =
        e.symm (OAI.HardSphere.semigroupLaplace T (e f)) := by
      unfold OAI.HardSphere.semigroupLaplace OAI.HardSphere.laplaceIntegrand
      refine Eq.trans ?_ (LinearIsometry.integral_comp_comm e.symm.toLinearIsometry _)
      apply integral_congr_ae
      filter_upwards with t
      simp only [localTransition_apply, LinearIsometryEquiv.coe_toLinearIsometry]
      exact (LinearMapClass.map_smul_of_tower e.symm _ _).symm
    rw [hint, hL, localResolvent_transport, LinearIsometryEquiv.symm_apply_apply]
  have h := OAI.HardSphere.semigroup_eq_heat (localTransition U O hU hb) hadd hc hnorm hself
    (localResolvent (.container U) O) (localResolvent_positive _ _)
    (localResolvent_norm_le _ _) hR ht
  rw [h]
  unfold localHeat
  rw [OAI.HardSphere.regularHeat_pos _ ht]

end SFLean.Full.W.FRONT202O
