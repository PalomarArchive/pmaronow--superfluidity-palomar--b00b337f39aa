module

public import SFLean.Full.Torus.InsertionNodes
public import SFLean.Full.Defs.Paths.LiftNodes
public import OAI.Analysis.HardSphere.Geometry.CenteredCircleLift

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators
open SFLean.Full.Defs.Paths SFLean.Full.Torus

namespace SFLean.Full.W.LTX037

theorem collision_pairs_closed (p : SlabParams) :
    IsClosed {z : RowPath p × RowPath p | collidesOn p z.2 z.1 univ} := by
  let A : Set ((RowPath p × RowPath p) × Time) :=
    {z | torusDistance (side p) (z.1.1 z.2) (z.1.2 z.2) ≤ r p}
  have hA : IsClosed A := by
    apply isClosed_le _ continuous_const
    unfold torusDistance
    fun_prop
  convert isClosedMap_fst_of_compactSpace A hA using 1
  ext z
  simp only [collidesOn, mem_ofPred_eq, mem_univ, true_and, mem_image, A]
  exact ⟨fun ⟨s, hs⟩ => ⟨(z, s), hs, rfl⟩,
    fun ⟨⟨w, s⟩, hs, hw⟩ => by
      change w = z at hw
      subst w
      exact ⟨s, hs⟩⟩

theorem pass_event_borel (p : SlabParams) (E : Exposed p) (i k : Row p) :
    MeasurableSet {z : RowPath p × RowPath p | pass p E i k z.1 z.2} := by
  by_cases h : cellDist p (anchor p E i) (anchor p E k) ≤ 123
  · have he : {z : RowPath p × RowPath p | pass p E i k z.1 z.2} =
        {z | collidesOn p z.2 z.1 univ}ᶜ := by
      ext z
      simp [SFLean.Full.Torus.pass, h, collidesOn]
    rw [he]
    exact (collision_pairs_closed p).measurableSet.compl
  · simp only [SFLean.Full.Torus.pass, h, false_implies, ofPred_true, MeasurableSet.univ]

theorem PairChecksBorelStatement_holds : PairChecksBorelStatement := by
  intro p _ E i k
  exact pass_event_borel p E i k

theorem fail_event_borel (p : SlabParams) (E : Exposed p) (i k : Row p)
    (η : RowPath p) : MeasurableSet {ω | ¬ pass p E i k ω η} := by
  exact ((pass_event_borel p E i k).preimage
    (measurable_id.prodMk measurable_const)).compl

theorem row_failure_le_collision (p : SlabParams) (E : Exposed p)
    (i j k : Row p) (η : RowPath p) :
    rowKernel p E i j {ω | ¬ pass p E i k ω η} ≤
      singleBridge p E i j {ω | ω ∈ widened p E i j ∧ collidesOn p η ω univ} := by
  rw [rowKernel, Measure.restrict_apply (fail_event_borel p E i k η)]
  apply measure_mono
  rintro ω ⟨hfail, hpermit⟩
  refine ⟨⟨hpermit.1, hpermit.2.1⟩, ?_⟩
  have hnot : ¬ ∀ s : Time, r p < torusDistance (side p) (ω s) (η s) :=
    fun h => hfail (fun _ => h)
  push Not at hnot
  obtain ⟨s, hs⟩ := hnot
  exact ⟨s, mem_univ _, hs⟩

theorem lift_projects (p : SlabParams) (ω : RowPath p) :
    isLift (side p) ω (lift p ω) :=
  Classical.epsilon_spec (lift_exists (side p) ω)

theorem torus_distance_le_lift (p : SlabParams) (ω : RowPath p) (u v : Time) :
    torusDistance (side p) (ω u) (ω v) ≤ ‖lift p ω u - lift p ω v‖ := by
  rw [torusDistance, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro c _
  have hc : dist (ω u c) (ω v c) ≤ ‖lift p ω u c - lift p ω v c‖ := by
    rw [dist_eq_norm, ← lift_projects p ω u c, ← lift_projects p ω v c,
      ← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  exact (sq_le_sq₀ dist_nonneg (norm_nonneg _)).mpr hc

theorem diameter_values_bdd (p : SlabParams) (ω : RowPath p) (A : Set Time) :
    BddAbove {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖lift p ω u - lift p ω v‖} := by
  refine ⟨2 * ‖lift p ω‖, ?_⟩
  rintro d ⟨u, _, v, _, rfl⟩
  exact (norm_sub_le _ _).trans (by
    linarith [ContinuousMap.norm_coe_le_norm (lift p ω) u,
      ContinuousMap.norm_coe_le_norm (lift p ω) v])

theorem lift_distance_le_diameter (p : SlabParams) (ω : RowPath p)
    {A : Set Time} {u v : Time} (hu : u ∈ A) (hv : v ∈ A) :
    ‖lift p ω u - lift p ω v‖ ≤ diameterOn p ω A :=
  le_csSup (diameter_values_bdd p ω A) ⟨u, hu, v, hv, rfl⟩

theorem window_clear (p : SlabParams) (ω η : RowPath p) (A : Set Time)
    (u : Time) (hu : u ∈ A) (S : ℝ)
    (hω : diameterOn p ω A ≤ S) (hη : diameterOn p η A ≤ S)
    (hsep : r p + 2*S < torusDistance (side p) (ω u) (η u)) :
    ∀ s ∈ A, r p < torusDistance (side p) (ω s) (η s) := by
  intro s hs
  have hωs := ((torus_distance_le_lift p ω u s).trans
    (lift_distance_le_diameter p ω hu hs)).trans hω
  have hηs := ((torus_distance_le_lift p η s u).trans
    (lift_distance_le_diameter p η hs hu)).trans hη
  have h₁ := OAI.HardSphere.torusDistance_triangle' (side p) (ω u) (ω s) (η u)
  have h₂ := OAI.HardSphere.torusDistance_triangle' (side p) (ω s) (η s) (η u)
  change torusDistance (side p) (ω u) (η u) ≤
    torusDistance (side p) (ω u) (ω s) + torusDistance (side p) (ω s) (η u) at h₁
  change torusDistance (side p) (ω s) (η u) ≤
    torusDistance (side p) (ω s) (η s) + torusDistance (side p) (η s) (η u) at h₂
  linarith

theorem EndpointWindowsStatement_holds : EndpointWindowsStatement := by
  intro p hp E hsep i hi j hj k _ hki l _ hlj η hη ω hω
  rcases hp with ⟨_, _, _, hD, _, _, _, hscales, _, _⟩
  have hDp : 0 < D p := lt_trans (by norm_num) hD
  have hwindow : 0 ≤ (D p)⁻¹/(2*p.t.val) :=
    div_nonneg (inv_nonneg.mpr hDp.le) (mul_nonneg (by norm_num) p.t.property.le)
  have hr : r p < 3*s0 p/4 := hscales.2.2.2.2.2.1
  rintro ⟨s, hs, hcoll⟩
  rcases hs with hs | hs
  · have hinit : r p + 2*(s0 p/8) < torusDistance (side p) (ω zeroTime) (η zeroTime) := by
      rw [hω.1.1, hη.1.1]
      linarith [hsep.1 i hi k hki]
    exact (window_clear p ω η (firstWindow p) zeroTime hwindow (s0 p/8)
      hω.1.2.2.2.2 hη.1.2.2.2.2 hinit s hs).not_ge hcoll
  · have hlast : oneTime ∈ lastWindow p := by
      change 1 - (D p)⁻¹/(2*p.t.val) ≤ 1
      linarith
    have hterm : r p + 2*(s0 p/8) < torusDistance (side p) (ω oneTime) (η oneTime) := by
      rw [hω.2.1, hη.2.1.1]
      linarith [hsep.2 j hj l hlj]
    exact (window_clear p ω η (lastWindow p) oneTime hlast (s0 p/8)
      hω.2.2.2.2.2 hη.2.1.2.2.2.2 hterm s hs).not_ge hcoll

end SFLean.Full.W.LTX037
