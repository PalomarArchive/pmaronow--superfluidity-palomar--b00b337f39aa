module

public import SFLean.W.ACAL25.Angles
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace SFLean.Full.W.ACAL25
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Fix2.THM1

theorem removal_inside_mem (g : Geometry) (hg : geometryValid g)
    (A : Finset Site) (hA : sitesValid g A) (x : Point) :
    0 ≤ (removalMasksV2 g A).inside x ∧ (removalMasksV2 g A).inside x ≤ 1 :=
  disjoint_sum_mem A (fun v => Real.cos (removalAngleV2 g v x))
    (fun v _ => (removalCos_mem g v x).1) (fun v _ => (removalCos_mem g v x).2)
    (fun v hv w hw hne => removalCos_disjoint g hg v w (hA v hv) (hA w hw) hne x)

theorem removal_outside_formula (g : Geometry) (hg : geometryValid g)
    (A : Finset Site) (hA : sitesValid g A) :
    (removalMasksV2 g A).outside =
      fun x => 1-∑ v ∈ A, (1-Real.sin (removalAngleV2 g v x)) := by
  funext x
  by_cases hx : ∃ v ∈ A, siteRadius g v x < 1/3
  · obtain ⟨v, hv, hr⟩ := hx
    have hr' : siteRadius g v x < 1/2 := hr.trans (by norm_num)
    change Real.sqrt (1-(∑ w ∈ A, Real.cos (removalAngleV2 g w x))^2) = _
    rw [removalCos_sum_of_near g hg A hA v hv x hr',
      removalDefect_sum_of_near g hg A hA v hv x hr']
    have ha := removalAngle_mem g v x
    rw [← Real.sin_eq_sqrt_one_sub_cos_sq ha.1 (by linarith [Real.pi_pos])]
    ring
  · push Not at hx
    have hc : ∀ v ∈ A, Real.cos (removalAngleV2 g v x) = 0 := by
      intro v hv
      rw [removalAngle_top g v x (hx v hv), Real.cos_pi_div_two]
    have hs : ∀ v ∈ A, 1-Real.sin (removalAngleV2 g v x) = 0 := by
      intro v hv
      rw [removalAngle_top g v x (hx v hv), Real.sin_pi_div_two, sub_self]
    simp only [removalMasksV2, Finset.sum_eq_zero hc, Finset.sum_eq_zero hs,
      zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_one]

theorem removal_masks_lipschitz (g : Geometry) (hg : geometryValid g)
    (A : Finset Site) (hA : sitesValid g A) :
    LipschitzWith 24 (removalMasksV2 g A).inside ∧
      LipschitzWith 24 (removalMasksV2 g A).outside := by
  constructor
  · exact disjoint_sum_lipschitz A (fun v x => Real.cos (removalAngleV2 g v x)) 24
      (fun v _ => by simpa only [one_mul, Function.comp_def] using
        Real.lipschitzWith_cos.comp (removalAngle_lipschitz g v))
      (fun v _ x => (removalCos_mem g v x).1)
      (fun v hv w hw => removalCos_disjoint g hg v w (hA v hv) (hA w hw))
  · rw [removal_outside_formula g hg A hA]
    have hd : LipschitzWith 24 (fun x => ∑ v ∈ A, (1-Real.sin (removalAngleV2 g v x))) :=
      disjoint_sum_lipschitz A (fun v x => 1-Real.sin (removalAngleV2 g v x)) 24
        (fun v _ => by
          have h : LipschitzWith 24 (fun x => Real.sin (removalAngleV2 g v x)) := by
            simpa only [one_mul, Function.comp_def] using
              Real.lipschitzWith_sin.comp (removalAngle_lipschitz g v)
          simpa only [zero_add] using (LipschitzWith.const (1 : ℝ)).sub h)
        (fun v _ x => (removalDefect_mem g v x).1)
        (fun v hv w hw => removalDefect_disjoint g hg v w (hA v hv) (hA w hw))
    simpa only [zero_add] using (LipschitzWith.const (1 : ℝ)).sub hd

theorem removal_partition (g : Geometry) (hg : geometryValid g)
    (A : Finset Site) (hA : sitesValid g A) (x : Point) :
    (removalMasksV2 g A).inside x ^ 2 + (removalMasksV2 g A).outside x ^ 2 = 1 := by
  have hb := removal_inside_mem g hg A hA x
  have hn : 0 ≤ 1-(removalMasksV2 g A).inside x ^ 2 := by nlinarith
  change (removalMasksV2 g A).inside x ^ 2 + Real.sqrt (1-(removalMasksV2 g A).inside x ^ 2)^2 = 1
  rw [Real.sq_sqrt hn]
  ring

def removalCore (g : Geometry) (A : Finset Site) : Set Point :=
  ⋃ v ∈ A, {x | siteRadius g v x ≤ 1/3}

theorem removalCore_closed (g : Geometry) (A : Finset Site) : IsClosed (removalCore g A) :=
  isClosed_biUnion_finset fun v _ => isClosed_le (siteRadius_lipschitz g v).continuous continuous_const

theorem removal_outside_core (g : Geometry) (A : Finset Site) (x : Point)
    (hx : x ∉ removalCore g A) :
    (removalMasksV2 g A).inside x = 0 ∧ (removalMasksV2 g A).outside x = 1 := by
  have hz : ∀ v ∈ A, Real.cos (removalAngleV2 g v x) = 0 := by
    intro v hv
    have hr : 1/3 ≤ siteRadius g v x := by
      by_contra h
      exact hx (mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, (lt_of_not_ge h).le⟩⟩)
    rw [removalAngle_top g v x hr, Real.cos_pi_div_two]
  simp [removalMasksV2, Finset.sum_eq_zero hz]

theorem removal_inside_support (g : Geometry) (A : Finset Site) :
    tsupport (removalMasksV2 g A).inside ⊆ centralRegion g A (1/2) := by
  have hs : Function.support (removalMasksV2 g A).inside ⊆ removalCore g A := by
    intro x hx
    by_contra hn
    exact hx (removal_outside_core g A x hn).1
  intro x hx
  have hc := closure_minimal hs (removalCore_closed g A) hx
  simp only [removalCore, mem_iUnion, mem_ofPred_eq] at hc
  obtain ⟨v, hv, hh⟩ := hc
  exact ⟨v, hv, fun c => (coordinateDistance_le_siteRadius g v x c).trans hh |>.trans_lt (by norm_num)⟩

theorem removal_inside_one (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : sitesValid g A) (x : Point) (hx : x ∈ centralRegion g A (1/4)) :
    (removalMasksV2 g A).inside x = 1 := by
  obtain ⟨v, hv, hx⟩ := hx
  have hr : siteRadius g v x ≤ 1/4 :=
    (siteRadius_le_iff g v x (by norm_num)).mpr fun c => (hx c).le
  change ∑ w ∈ A, Real.cos (removalAngleV2 g w x) = 1
  rw [removalCos_sum_of_near g hg A hA v hv x (lt_of_le_of_lt hr (by norm_num)),
    removalAngle_zero g v x hr, Real.cos_zero]

theorem removal_maskCost_bound (g : Geometry) (hg : geometryValid g)
    (A : Finset Site) (hA : sitesValid g A) (x : Point) :
    maskCost (removalMasksV2 g A) x ≤ 3456 := by
  have hl := removal_masks_lipschitz g hg A hA
  have h₁ : ∀ c : Fin 3, ‖fderiv ℝ (removalMasksV2 g A).inside x (Pi.single c 1)‖^2 ≤ 24^2 := by
    intro c
    have h := coordinate_fderiv_bound _ 24 hl.1 x c
    change ‖fderiv ℝ (removalMasksV2 g A).inside x (Pi.single c 1)‖ ≤ 24 at h
    nlinarith [norm_nonneg (fderiv ℝ (removalMasksV2 g A).inside x (Pi.single c 1))]
  have h₂ : ∀ c : Fin 3, ‖fderiv ℝ (removalMasksV2 g A).outside x (Pi.single c 1)‖^2 ≤ 24^2 := by
    intro c
    have h := coordinate_fderiv_bound _ 24 hl.2 x c
    change ‖fderiv ℝ (removalMasksV2 g A).outside x (Pi.single c 1)‖ ≤ 24 at h
    nlinarith [norm_nonneg (fderiv ℝ (removalMasksV2 g A).outside x (Pi.single c 1))]
  have h₁' := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset (Fin 3))) => h₁ c)
  have h₂' := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset (Fin 3))) => h₂ c)
  norm_num at h₁' h₂'
  have ht := add_le_add h₁' h₂'
  norm_num [maskCost, Real.norm_eq_abs, sq_abs] at ht ⊢
  exact ht

theorem removal_maskCost_zero (g : Geometry) (A : Finset Site) (x : Point)
    (hx : x ∉ removalCore g A) : maskCost (removalMasksV2 g A) x = 0 := by
  have hn : (removalCore g A)ᶜ ∈ 𝓝 x := (removalCore_closed g A).isOpen_compl.mem_nhds hx
  have h₁ : (removalMasksV2 g A).inside =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hn] with y hy
    exact (removal_outside_core g A y hy).1
  have h₂ : (removalMasksV2 g A).outside =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [hn] with y hy
    exact (removal_outside_core g A y hy).2
  unfold maskCost
  rw [h₁.fderiv_eq, h₂.fderiv_eq]
  simp

theorem removal_profile_cost (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : sitesValid g A) (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi) (x : Point) :
    (removalMasksV2 g A).inside x ^ 2 + maskCost (removalMasksV2 g A) x ≤
      3457*centralProfileV2 g A chi x := by
  by_cases hx : x ∈ removalCore g A
  · simp only [removalCore, mem_iUnion, mem_ofPred_eq] at hx
    obtain ⟨v, hv, hr⟩ := hx
    rw [centralProfile_one g hg A hA chi hc v hv x
      (fun c => (coordinateDistance_le_siteRadius g v x c).trans hr)]
    have hb := removal_inside_mem g hg A hA x
    have hk := removal_maskCost_bound g hg A hA x
    nlinarith
  · rw [(removal_outside_core g A x hx).1, removal_maskCost_zero g A x hx]
    have hb := (centralProfile_mem g hg A hA chi hc x).1
    nlinarith

theorem removal_masks_periodic (g : Geometry) (A : Finset Site) :
    periodicReal g 1 (fun X => (removalMasksV2 g A).inside (X 0)) ∧
      periodicReal g 1 (fun X => (removalMasksV2 g A).outside (X 0)) := by
  cases g with
  | container _ => exact ⟨trivial, trivial⟩
  | torus L =>
    have hi (x : Point) (z : Fin 3 → ℤ) :
        (removalMasksV2 (.torus L) A).inside (fun c => x c+L.val*(z c : ℝ)) =
          (removalMasksV2 (.torus L) A).inside x := by
      simp only [removalMasksV2, removalAngleV2, coordinateDistance_periodic]
    have ho (x : Point) (z : Fin 3 → ℤ) :
        (removalMasksV2 (.torus L) A).outside (fun c => x c+L.val*(z c : ℝ)) =
          (removalMasksV2 (.torus L) A).outside x := by
      change Real.sqrt (1-(removalMasksV2 (.torus L) A).inside
        (fun c => x c+L.val*(z c : ℝ))^2) = _
      rw [hi]
      rfl
    constructor
    · intro z X
      exact congrArg (fun t : ℝ => (t : ℂ)) (hi (X 0) (z 0))
    · intro z X
      exact congrArg (fun t : ℝ => (t : ℂ)) (ho (X 0) (z 0))

theorem removal_masks_valid (g : Geometry) (hg : geometryValid g)
    (A : Finset Site) (hA : sitesValid g A) :
    masksValid g (centralRegion g A (1/2)) (removalMasksV2 g A) := by
  have hl := removal_masks_lipschitz g hg A hA
  have hp := removal_masks_periodic g A
  exact ⟨⟨24, hl⟩, hp.1, hp.2, removal_partition g hg A hA, removal_inside_support g A⟩

end SFLean.Full.W.ACAL25
