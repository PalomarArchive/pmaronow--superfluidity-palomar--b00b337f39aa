module

public import SFLean.W.CC01.CFK.GaussianTaylor
public import SFLean.W.CC01.CFK.SupportedLimit

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.CC01.CFK

open SFLean.Full.Contrib.CC01.CFK

theorem killed_generator_estimates {N : ℕ} {U : Set R3} {a : ℝ} (hU : IsOpen U)
    (f : Ambient N → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ containerAllowed N U a) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ n X, ‖(generatorTime n)⁻¹ •
        (f X - motionAverage N U a (generatorTime n) f X)‖ ≤ B) ∧
      ∀ X, Tendsto (fun n => (generatorTime n)⁻¹ •
        (f X - motionAverage N U a (generatorTime n) f X)) atTop
          (𝓝 (negativeLaplacian N f X)) := by
  obtain ⟨M, hM, hfree⟩ := free_generator_bound hf hc
  obtain ⟨C, hC, hCf⟩ := (hc.isCompact_range hf.continuous).isBounded.exists_pos_norm_le
  have hfC (X : Ambient N) : ‖f X‖ ≤ C := hCf _ ⟨X, rfl⟩
  obtain ⟨δ, hδpos, hδ⟩ := hc.exists_cthickening_subset_open
    (F2OP008.containerAllowed_isOpen N U a hU) hsupp
  let A := C * OAI.HardSphere.pathTailConstant N *
    (2 * dimensionBound N * OAI.HardSphere.Wiener.normMultiplier / δ)^8 * 16
  have hA : 0 ≤ A := by
    have ha := OAI.HardSphere.pathTailConstant_nonneg N
    dsimp [A]
    positivity
  let E (n : ℕ) (X : Ambient N) := (generatorTime n)⁻¹ •
    (freeAverage N (generatorTime n) f X - motionAverage N U a (generatorTime n) f X)
  have hE (n : ℕ) (X : Ambient N) : ‖E n X‖ ≤ A * (generatorTime n)^3 := by
    have H := average_free_order4 N U a hU f hf.continuous.measurable C hC.le hfC δ
      hδpos hδ (generatorTime n) (generatorTime_pos n) X
    rw [norm_sub_rev] at H
    dsimp only [E]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (generatorTime_pos n))]
    calc
      _ ≤ (generatorTime n)⁻¹ * (A * (generatorTime n)^4) :=
        mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (generatorTime_pos n).le)
      _ = _ := by field_simp
  have hElim (X : Ambient N) : Tendsto (fun n => E n X) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => hE n X)
    simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero] using
      (generatorTime_tendsto.pow 3).const_mul A
  have he (n : ℕ) (X : Ambient N) :
      (generatorTime n)⁻¹ • (f X - freeAverage N (generatorTime n) f X) + E n X =
        (generatorTime n)⁻¹ • (f X - motionAverage N U a (generatorTime n) f X) := by
    dsimp only [E]
    module
  refine ⟨M + A, add_nonneg hM hA, ?_, ?_⟩
  · intro n X
    rw [← he]
    calc
      _ ≤ ‖(generatorTime n)⁻¹ • (f X - freeAverage N (generatorTime n) f X)‖ + ‖E n X‖ :=
        norm_add_le _ _
      _ ≤ M + A * (generatorTime n)^3 := add_le_add (hfree _ (generatorTime_pos n) X) (hE n X)
      _ ≤ M + A := by
        have ht : (generatorTime n)^3 ≤ 1 :=
          pow_le_one₀ (generatorTime_pos n).le (generatorTime_le_one n)
        simpa only [mul_one] using add_le_add_right (mul_le_mul_of_nonneg_left ht hA) M
  · intro X
    simpa only [he, add_zero] using (free_generator_tendsto hf hc X).add (hElim X)

theorem smoothWeakGenerator_holds : ContainerSmoothWeakGeneratorStatement := by
  intro N _ U a hU hb _ _ v hv u
  let : IsFiniteMeasureOnCompacts (ambientLaw N) := by unfold ambientLaw; infer_instance
  obtain ⟨f, hf, hc, hsupp, hsym, hfm, hdfm, hj⟩ := hv
  have hvf : (formEmbedding N U a v : ContainerL2 N) = hfm.toLp f := by
    change scalar (v : ContainerJet N) = _
    rw [hj]
    rfl
  have hv_ae : (formEmbedding N U a v : ContainerL2 N) =ᵐ[ambientLaw N] f := by
    rw [hvf]
    exact hfm.coeFn_toLp
  obtain ⟨M, hM, hMf⟩ := (hc.isCompact_range hf.continuous).isBounded.exists_pos_norm_le
  have hfM (X : Ambient N) : ‖f X‖ ≤ M := hMf _ ⟨X, rfl⟩
  obtain ⟨C, hC, hbound, hlim⟩ := killed_generator_estimates hU f hf hc hsupp
  let F (n : ℕ) (X : Ambient N) := (generatorTime n)⁻¹ •
    (f X - motionAverage N U a (generatorTime n) f X)
  have hfzero (X : Ambient N) (hX : X ∉ containerAllowed N U a) : f X = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx => hX (hsupp hx))
  have hFzero (n : ℕ) (X : Ambient N) (hX : X ∉ containerAllowed N U a) : F n X = 0 := by
    simp only [F, hfzero X hX, motionAverage_zero_outside N U a _ f X hX, sub_self, smul_zero]
  have hzero (X : Ambient N) (hX : X ∉ containerAllowed N U a) : negativeLaplacian N f X = 0 := by
    have hl : Tendsto (fun n => F n X) atTop (𝓝 (negativeLaplacian N f X)) := hlim X
    have hz : Tendsto (fun n => F n X) atTop (𝓝 (0 : ℂ)) := by
      rw [show (fun n => F n X) = (fun _ => (0 : ℂ)) from funext fun n => hFzero n X hX]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hl hz
  have hfb (X : Ambient N) : ‖negativeLaplacian N f X‖ ≤ C :=
    le_of_tendsto (hlim X).norm (Eventually.of_forall fun n => hbound n X)
  have hF (n : ℕ) : MemLp (F n) 2 (ambientLaw N) := by
    apply CDT.supported_memLp N U a hU hb (F n) _ C (hbound n) (hFzero n)
    have hm : Measurable (fun X => f X - motionAverage N U a (generatorTime n) f X) :=
      hf.continuous.measurable.sub (motionAverage_measurable N U a hU _ f hf.continuous.measurable)
    exact (Measurable.fun_const_smul hm ((generatorTime n)⁻¹)).aestronglyMeasurable
  have hL := supported_toLp_tendsto
    (F2OP008.containerAllowed_isOpen N U a hU).measurableSet
    (F2OP008.containerAllowed_measure_lt_top N U a hb).ne hF
    (negativeLaplacian_memLp hf hc) C hbound hfb hFzero hzero (Eventually.of_forall hlim)
  let D (n : ℕ) : containerSpace N U a := (((generatorTime n)⁻¹ : ℝ) : ℂ) •
    (formEmbedding N U a v - transition N U a hU hb (generatorTime n) (formEmbedding N U a v))
  have hD (n : ℕ) : (D n : ContainerL2 N) = (hF n).toLp (F n) := by
    apply Lp.ext
    have hk := transition_ae_motionAverage N U a hU hb (generatorTime n) (generatorTime_pos n)
      f (hf.continuous.integrable_of_hasCompactSupport hc) hf.continuous.measurable
      M hM.le hfM hsym (formEmbedding N U a v) hv_ae
    filter_upwards [(hF n).coeFn_toLp, hv_ae, hk,
      Lp.coeFn_smul (((generatorTime n)⁻¹ : ℝ) : ℂ)
        ((formEmbedding N U a v : ContainerL2 N) -
          (transition N U a hU hb (generatorTime n) (formEmbedding N U a v) : ContainerL2 N)),
      Lp.coeFn_sub (formEmbedding N U a v : ContainerL2 N)
        (transition N U a hU hb (generatorTime n) (formEmbedding N U a v) : ContainerL2 N)]
      with X hX hvX hkX hsm hsub
    change ((((generatorTime n)⁻¹ : ℝ) : ℂ) •
      ((formEmbedding N U a v : ContainerL2 N) -
        (transition N U a hU hb (generatorTime n) (formEmbedding N U a v) : ContainerL2 N))) X = _
    rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, hvX, hkX, hX]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  have hp := hL.inner (𝕜 := ℂ) (tendsto_const_nhds (x :=
    (formEmbedding N U a u : ContainerL2 N)))
  simp_rw [← hD] at hp
  have hu : (u : ContainerJet N) ∈ containerFormDomain N U a :=
    formSubmodule_eq N U a ▸ u.property
  have he := smooth_kinetic_pairing N U a f hf hc hfm hdfm (u : ContainerJet N) hu
  rw [← hj] at he
  have he' : inner ℂ ((negativeLaplacian_memLp hf hc).toLp (negativeLaplacian N f))
      (formEmbedding N U a u : ContainerL2 N) = kineticPair (v : ContainerJet N) (u : ContainerJet N) :=
    he.symm
  rw [he'] at hp
  exact hp

end SFLean.Full.W.CC01.CFK
