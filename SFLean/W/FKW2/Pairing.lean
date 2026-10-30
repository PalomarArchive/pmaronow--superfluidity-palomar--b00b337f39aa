module

public import SFLean.W.FKW2.EndpointLaw
public import SFLean.W.CC01.CFK.ZeroContinuity

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.FKW2

open SFLean.Full.W.CC01.CFK

theorem observable_eq_endpoint_indicator (N : ℕ) (U : Set R3) (a t : ℝ)
    (g : Ambient N → ℂ) (p : Sample N) :
    observable N U a g (motion N t (Fix2.OP.configurationStart p.1) p.2) =
      (survival N U a t).indicator (fun q => g (endpoint N t q)) p := by
  have he : g (ambientMotion N t p.2 p.1 1) = g (endpoint N t p) := by
    rw [ambientMotion_endpoint]
    rfl
  by_cases hs : motion N t (Fix2.OP.configurationStart p.1) p.2 ∈
      Paths.containerSurvives N Fix2.OP.unitLength a U
  · rw [observable, indicator_of_mem hs, indicator_of_mem
      (show p ∈ survival N U a t from hs)]
    exact he
  · rw [observable, indicator_of_notMem hs, indicator_of_notMem
      (show p ∉ survival N U a t from hs)]

theorem nice_path_pairing (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (g : Ambient N → ℂ) (hgi : Integrable g (ambientLaw N)) (hgm : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hgC : ∀ X, ‖g X‖ ≤ C)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) Y, g (ambientPermute σ Y) = g Y)
    (f : containerSpace N U a) (hf : (f : ContainerL2 N) =ᵐ[ambientLaw N] g) :
    inner ℂ (pullStart N (f : ContainerL2 N))
      (survivalMultiplier N U a t hU (pullEnd N t (f : ContainerL2 N))) =
        inner ℂ f (transition N U a hU hb t f) := by
  let : SFinite (ambientLaw N) := by unfold ambientLaw; infer_instance
  let f0 := pullStart N (f : ContainerL2 N)
  let f1 := survivalMultiplier N U a t hU (pullEnd N t (f : ContainerL2 N))
  have h0 : f0 =ᵐ[sampleLaw N] fun p => g p.1 :=
    (pullStart_ae N _).trans (measurePreserving_fst.quasiMeasurePreserving.ae hf)
  have h1 : f1 =ᵐ[sampleLaw N] fun p =>
      observable N U a g (motion N t (Fix2.OP.configurationStart p.1) p.2) := by
    filter_upwards [indicatorL2_ae (sampleLaw N) (survival N U a t)
      (survival_measurable N U a t hU) (pullEnd N t (f : ContainerL2 N)),
      pullEnd_ae N t (f : ContainerL2 N),
      (endpoint_preserving N t).quasiMeasurePreserving.ae hf] with p hM he hrep
    change f1 p = _ at hM
    rw [hM, observable_eq_endpoint_indicator]
    by_cases hs : p ∈ survival N U a t
    · simpa only [indicator_of_mem hs] using he.trans hrep
    · simp only [indicator_of_notMem hs]
  let F : Sample N → ℂ := fun p => star (g p.1) *
    observable N U a g (motion N t (Fix2.OP.configurationStart p.1) p.2)
  have hpair : (fun p => inner ℂ (f0 p) (f1 p)) =ᵐ[sampleLaw N] F := by
    filter_upwards [h0, h1] with p h0p h1p
    rw [h0p, h1p, RCLike.inner_apply]
    exact mul_comm _ _
  have hF : Integrable F (sampleLaw N) :=
    (L2.integrable_inner f0 f1).congr hpair
  have htr := transition_ae_motionAverage N U a hU hb t ht g hgi hgm C hC hgC hsym f hf
  calc
    _ = ∫ p, F p ∂sampleLaw N := by
      rw [L2.inner_def]
      exact integral_congr_ae hpair
    _ = ∫ X, star (g X) * motionAverage N U a t g X ∂ambientLaw N := by
      rw [show sampleLaw N = (ambientLaw N).prod (OAI.HardSphere.coordinateWiener N)
        from rfl, integral_prod _ hF]
      apply integral_congr_ae
      exact Eventually.of_forall fun X =>
        integral_const_mul (star (g X))
          (fun w => observable N U a g (motion N t (Fix2.OP.configurationStart X) w))
    _ = _ := by
      change _ = inner ℂ (f : ContainerL2 N)
        (transition N U a hU hb t f : ContainerL2 N)
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf, htr] with X hX hY
      rw [hX, hY, RCLike.inner_apply]
      exact mul_comm _ _

theorem smooth_path_pairing (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (u : ContainerJet N) (hu : u ∈ containerSmoothJets N U a)
    (f : containerSpace N U a) (hf : (f : ContainerL2 N) = scalar u) :
    inner ℂ (pullStart N (f : ContainerL2 N))
      (survivalMultiplier N U a t hU (pullEnd N t (f : ContainerL2 N))) =
        inner ℂ f (transition N U a hU hb t f) := by
  obtain ⟨g, hg, hc, _, hsym, hglp, hgrad, hjet⟩ := hu
  have hrep : (f : ContainerL2 N) =ᵐ[ambientLaw N] g := by
    rw [hf, hjet]
    exact hglp.coeFn_toLp
  obtain ⟨C, hC, hgC⟩ := (hc.isCompact_range hg.continuous).isBounded.exists_pos_norm_le
  let : IsFiniteMeasureOnCompacts (ambientLaw N) := by unfold ambientLaw; infer_instance
  exact nice_path_pairing N U a hU hb t ht g
    (hg.continuous.integrable_of_hasCompactSupport hc) hg.continuous.measurable
    C hC.le (fun X => hgC _ ⟨X, rfl⟩) hsym f hrep

end SFLean.Full.W.FKW2
