module

public import SFLean.Full.ThermalLocal.ContainerNodes
public import SFLean.Full.ThermalLocal.Useful

@[expose] public section

/-! Proved Euclidean projection and assembly from the listed geometric leaves. -/
noncomputable section
open MeasureTheory Set
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths

theorem projection_diameter : ProjectionDiameterStatement := by
  intro N L x i a b
  let : Fact (0 < L.val) := ⟨L.property⟩
  let γ := particlePath N L (projectedPath N L x) i
  let z := liftedPath L γ
  have hz : isLift L γ z := Classical.epsilon_spec (SFLean.Full.Defs.Paths.lift_exists L γ)
  have hdiff (j : Fin 3) (s q : Time) : z s j-x s i j = z q j-x q i j := by
    have hc (t : Time) : ((z t j-x t i j : ℝ) : AddCircle L.val) = 0 := by
      rw [AddCircle.coe_sub, hz t j]
      exact sub_self _
    exact (AddCircle.isCoveringMap_coe L.val).const_of_comp
      (show Continuous (fun t : Time => z t j-x t i j) by fun_prop)
      (fun s t => (hc s).trans (hc t).symm) s q
  change euclideanDiameter a b z = euclideanDiameter a b (containerParticlePath N x i)
  apply congrArg norm
  apply ContinuousMap.ext
  intro u
  change Real.sqrt (∑ j : Fin 3, (z (interval a b u.1) j-z (interval a b u.2) j)^2) =
    Real.sqrt (∑ j : Fin 3, (x (interval a b u.1) i j-x (interval a b u.2) i j)^2)
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h := hdiff j (interval a b u.1) (interval a b u.2)
  congr 1
  linarith

theorem assemble_container_projection (hchart : FiniteContainerChartStatement)
    (hevents : ContainerCertificateProjectionStatement)
    (huseful : ContainerUsefulProjectionStatement) : ContainerProjectionStatement := by
  intro N p hp v x
  obtain ⟨K,L,w,hK,hLK,hL,hgeom,hc,hbound⟩ := hchart N p hp v x
  obtain ⟨hcert,hE,hstart⟩ := hevents N K L p hgeom hL v w hc x hbound
    (fun i a b => projection_diameter N L x i a b)
  exact ⟨K,L,w,hL,hgeom,hc,hcert,hE,hstart,huseful N K L p hgeom hL v w hc x hE⟩

theorem container_wall_survival : ContainerWallSurvivalStatement := by
  intro U R v hR hv p f hf s
  by_contra hn
  have h := hv.2 (euclideanPoint (f s)) hn
  have hb := hf.2 s
  have he : euclideanPoint (f s-integerPoint v) = euclideanPoint (f s)-integerCenter v := rfl
  rw [he] at hb
  linarith

theorem assemble_container_useful (hprojection : ContainerProjectionStatement) :
    ContainerUsefulLabelsStatement := by
  intro ell b Alo A H C hell hb hAlo hA hH hC
  obtain ⟨t₀,ht₀,ht₀1,hs⟩ := useful_labels ell b Alo A H C hell hb hAlo hA hH hC
  refine ⟨t₀,ht₀,ht₀1,?_⟩
  intro t ht htt
  obtain ⟨D₁,hD₁,hs⟩ := hs t ht htt
  refine ⟨max D₁ t⁻¹, hD₁.trans (le_max_left _ _), ?_⟩
  intro D α hDD hαlo hαA N _ theta htheta p v x hcert
  have hd : D₁ ≤ D := (le_max_left _ _).trans hDD
  have hDp : 0 < D := zero_lt_one.trans_le (hD₁.trans hd)
  have hα : 0 < α := hAlo.trans_le hαlo
  have htime : D⁻¹ ≤ t := by
    have h := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hDD) ht.le
    rw [mul_inv_cancel₀ ht.ne'] at h
    rw [← one_div]
    exact (div_le_iff₀ hDp).mpr (by simpa only [mul_comm] using h)
  have hp : ContainerParametersReady p := ⟨hDp,hα,ht,hb,htime⟩
  obtain ⟨K,L,w,hL,hgeom,hc,hproj,hE,hstart,hU⟩ := hprojection N p hp v x
  have h := hs D α hd hαlo hαA N K L hL theta htheta w (integerPoint v) hc
    (projectedPath N L x) (hproj.mp hcert)
  rcases h with ⟨h1,h2,h3,h4⟩
  rw [hE] at h1 h2
  rw [hstart] at h4
  have hcard : ((usefulLabels L p w (integerPoint v) (projectedPath N L x)).card : ℝ) ≤
      ((containerUsefulLabels p v x).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hU
  exact ⟨h1,h2.trans hcard,h3.trans hcard,h4⟩

theorem assemble_container (hchart : FiniteContainerChartStatement)
    (hevents : ContainerCertificateProjectionStatement)
    (huseful : ContainerUsefulProjectionStatement) : ContainerUsefulLabelsStatement :=
  assemble_container_useful (assemble_container_projection hchart hevents huseful)

end SFLean.Full.ThermalLocal
