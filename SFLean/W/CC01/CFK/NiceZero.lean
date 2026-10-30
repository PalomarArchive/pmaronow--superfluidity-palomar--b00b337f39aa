module

public import SFLean.W.CC01.CFK.MotionKernel
public import SFLean.W.CC01.CFK.SupportedLimit

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.CC01.CFK

theorem transition_ae_motionAverage (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (g : Ambient N → ℂ) (hg : Integrable g (ambientLaw N)) (hgm : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hgC : ∀ X, ‖g X‖ ≤ C)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) Y, g (ambientPermute σ Y) = g Y)
    (f : containerSpace N U a) (hf : (f : ContainerL2 N) =ᵐ[ambientLaw N] g) :
    (transition N U a hU hb t f : ContainerL2 N) =ᵐ[ambientLaw N]
      motionAverage N U a t g := by
  rw [transition_pos N U a hU hb t ht]
  filter_upwards [action_ae N U a hU hb t ht f] with X hX
  rw [hX]
  calc
    _ = ∫ Y, Fix2.OP.containerKernel N U a t X Y * g Y ∂ambientLaw N :=
      integral_congr_ae (hf.mono fun Y hY => by rw [hY])
    _ = _ := bose_integral_eq_motionAverage N U a hU ⟨t, ht⟩ g hg hgm C hC hgC hsym X

theorem nice_zero (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (g : Ambient N → ℂ) (hg : Continuous g)
    (hgi : Integrable g (ambientLaw N)) (hglp : MemLp g 2 (ambientLaw N))
    (hz : ∀ X, X ∉ containerAllowed N U a → g X = 0)
    (C : ℝ) (hC : 0 ≤ C) (hgC : ∀ X, ‖g X‖ ≤ C)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) Y, g (ambientPermute σ Y) = g Y)
    (f : containerSpace N U a) (hf : (f : ContainerL2 N) =ᵐ[ambientLaw N] g) :
    Tendsto (fun t : ℝ => transition N U a hU hb t f) (𝓝 0) (𝓝 f) := by
  let H (t : ℝ) (X : Ambient N) := if 0 < t then motionAverage N U a t g X else g X
  have hHz (t : ℝ) (X : Ambient N) (hX : X ∉ containerAllowed N U a) : H t X = 0 := by
    dsimp only [H]
    split_ifs
    · exact motionAverage_zero_outside N U a t g X hX
    · exact hz X hX
  have hHb (t : ℝ) (X : Ambient N) : ‖H t X‖ ≤ C := by
    dsimp only [H]
    split_ifs
    · exact motionAverage_bound N U a t g C hC hgC X
    · exact hgC X
  have hH (t : ℝ) : MemLp (H t) 2 (ambientLaw N) := by
    apply CDT.supported_memLp N U a hU hb _ _ C (hHb t) (hHz t)
    by_cases ht : 0 < t
    · simpa only [H, ite_eq_left ht] using
        (motionAverage_measurable N U a hU t g hg.measurable).aestronglyMeasurable
    · simpa only [H, ite_eq_right ht] using hg.measurable.aestronglyMeasurable
  have hlim (X : Ambient N) : Tendsto (fun t : ℝ => H t X) (𝓝 0) (𝓝 (g X)) := by
    have he : (containerAllowed N U a).indicator g X = g X := by
      by_cases hX : X ∈ containerAllowed N U a
      · exact indicator_of_mem hX g
      · rw [indicator_of_notMem hX, hz X hX]
    have h := motionAverage_tendsto_zero N U a hU g hg C hC hgC X
    rw [he] at h
    exact h.if' tendsto_const_nhds
  have hEq (t : ℝ) : (hH t).toLp (H t) =
      (transition N U a hU hb t f : ContainerL2 N) := by
    apply Lp.ext
    by_cases ht : 0 < t
    · filter_upwards [(hH t).coeFn_toLp,
        transition_ae_motionAverage N U a hU hb t ht g hgi hg.measurable C hC hgC hsym f hf]
        with X hX hY
      exact hX.trans (by simpa only [H, ite_eq_left ht] using hY.symm)
    · have htr : transition N U a hU hb t f = f := by
        simp only [transition, dite_eq_right ht, one_apply_eq_self]
      rw [htr]
      filter_upwards [(hH t).coeFn_toLp, hf] with X hX hY
      exact hX.trans (by simpa only [H, ite_eq_right ht] using hY.symm)
  have hfEq : hglp.toLp g = (f : ContainerL2 N) :=
    Lp.ext (hglp.coeFn_toLp.trans hf.symm)
  have hl := supported_toLp_tendsto
    (F2OP008.containerAllowed_isOpen N U a hU).measurableSet
    (F2OP008.containerAllowed_measure_lt_top N U a hb).ne hH hglp C hHb hgC hHz hz
    (Filter.Eventually.of_forall hlim)
  simp only [hEq, hfEq] at hl
  exact tendsto_subtype_rng.mpr hl

theorem smoothJet_zero (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (u : ContainerJet N) (hu : u ∈ containerSmoothJets N U a) :
    let f : containerSpace N U a := ⟨scalar u,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, subset_closure hu, rfl⟩)⟩
    Tendsto (fun t : ℝ => transition N U a hU hb t f) (𝓝 0) (𝓝 f) := by
  obtain ⟨g, hg, hc, hs, hsym, hglp, hgrad, rfl⟩ := hu
  dsimp only
  obtain ⟨C, hC, hgC⟩ := (hc.isCompact_range hg.continuous).isBounded.exists_pos_norm_le
  have hbound (X : Ambient N) : ‖g X‖ ≤ C := hgC _ ⟨X, rfl⟩
  let : IsFiniteMeasureOnCompacts (ambientLaw N) := by unfold ambientLaw; infer_instance
  exact nice_zero N U a hU hb g hg.continuous (hg.continuous.integrable_of_hasCompactSupport hc)
    hglp (fun X hX => image_eq_zero_of_notMem_tsupport (fun h => hX (hs h)))
    C hC.le hbound hsym _ hglp.coeFn_toLp

end SFLean.Full.W.CC01.CFK
