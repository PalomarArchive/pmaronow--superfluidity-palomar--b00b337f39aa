module

public import SFLean.W.ACAL40.Domain

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.CFD31
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem realMultiplier_memLp {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) : MemLp (fun X => (G X : ℂ)) ∞ (configLaw g j) := by
  obtain ⟨K, hK⟩ := hG.2.2.1
  obtain ⟨M, hM⟩ := hG.2.2.2
  apply memLp_top_of_bound hK.continuous.measurable.complex_ofReal.aestronglyMeasurable M
  filter_upwards [] with X
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hM X

theorem realMultiplier_derivative_memLp {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (p : Direction j) :
    MemLp (fun X => (fderiv ℝ G X (Pi.single p.1 (Pi.single p.2 1)) : ℂ)) ∞
      (configLaw g j) := by
  obtain ⟨K, hK⟩ := hG.2.2.1
  apply memLp_top_of_bound
    (measurable_fderiv_apply_const ℝ G _).complex_ofReal.aestronglyMeasurable K
  filter_upwards [] with X
  calc
    _ = ‖fderiv ℝ G X (Pi.single p.1 (Pi.single p.2 1))‖ := Complex.norm_real _
    _ ≤ ‖fderiv ℝ G X‖ * ‖(Pi.single p.1 (Pi.single p.2 (1 : ℝ)) : Config j)‖ :=
      (fderiv ℝ G X).le_opNorm _
    _ ≤ K := by simpa only [Pi.norm_single, norm_one, mul_one] using
      norm_fderiv_le_of_lipschitz ℝ hK

def realOnScalar {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) : Scalar g j →L[ℂ] Scalar g j :=
  OAI.L2Multiplier.clm _ (realMultiplier_memLp hG)

def realDerivativeScalar {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (p : Direction j) : Scalar g j →L[ℂ] Scalar g j :=
  OAI.L2Multiplier.clm _ (realMultiplier_derivative_memLp hG p)

def realOnJet {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) : Jet g j →L[ℂ] Jet g j :=
  ((realOnScalar hG).comp (.fst ℂ _ _)).prod (.pi fun p =>
    (realOnScalar hG).comp ((ContinuousLinearMap.proj p).comp (.snd ℂ _ _)) +
    (realDerivativeScalar hG p).comp (.fst ℂ _ _))

theorem realOnJet_fst_coe {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Jet g j) :
    (realOnJet hG u).1 =ᵐ[configLaw g j] fun X => (G X : ℂ) * u.1 X :=
  OAI.L2Multiplier.coe_clm _ (realMultiplier_memLp hG) _

theorem realOnJet_snd_coe {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Jet g j) (p : Direction j) :
    (realOnJet hG u).2 p =ᵐ[configLaw g j] fun X =>
      (G X : ℂ) * u.2 p X +
        (fderiv ℝ G X (Pi.single p.1 (Pi.single p.2 1)) : ℂ) * u.1 X := by
  filter_upwards [OAI.L2Multiplier.coe_clm _ (realMultiplier_memLp hG) (u.2 p),
    OAI.L2Multiplier.coe_clm _ (realMultiplier_derivative_memLp hG p) u.1,
    Lp.coeFn_add (realOnScalar hG (u.2 p)) (realDerivativeScalar hG p u.1)]
      with X h1 h2 h3
  exact h3.trans (congrArg₂ (· + ·) h1 h2)

theorem realOnJet_mem_smoothCore {g : Geometry} {r : ℝ} {j : ℕ}
    {O : Set Point} {b : Bool} {G : Config j → ℝ} (hG : multiplierValid g j G)
    (hGs : ContDiff ℝ ∞ G) {u : Jet g j} (hu : u ∈ smoothCore g r j O b) :
    realOnJet hG u ∈ smoothCore g r j O b := by
  obtain ⟨f, hfs, hfper, hfc, hfsupp, hfsym, hf, hd, rfl⟩ := hu
  let F : Config j → ℂ := fun X => (G X : ℂ) * f X
  have hFs : ContDiff ℝ ∞ F := (Complex.ofRealCLM.contDiff.comp hGs).mul hfs
  have hFp : periodic g j F := by
    cases g with
    | container U => trivial
    | torus L =>
      intro z X
      dsimp only [F]
      rw [Complex.ofReal_injective (hG.1 z X), hfper z X]
  have hFc : match g with | .torus _ => True | .container _ => HasCompactSupport F := by
    cases g with
    | torus L => trivial
    | container U => exact hfc.mul_left
  have hF : MemLp F 2 (configLaw g j) := (realMultiplier_memLp hG).mul hf
  have hder (p : Direction j) : derivative j F p = fun X =>
      (G X : ℂ) * derivative j f p X +
        (fderiv ℝ G X (Pi.single p.1 (Pi.single p.2 1)) : ℂ) * f X := by
    funext X
    have h := (Complex.ofRealCLM.hasFDerivAt.comp X
      (hGs.differentiable (by simp) X).hasFDerivAt).mul
        (hfs.differentiable (by simp) X).hasFDerivAt
    change HasFDerivAt F _ X at h
    unfold derivative
    rw [h.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Function.comp_apply]
    ring
  have hDF (p : Direction j) : MemLp (derivative j F p) 2 (configLaw g j) := by
    rw [hder]
    exact ((realMultiplier_memLp hG).mul (hd p)).add
      ((realMultiplier_derivative_memLp hG p).mul hf)
  refine ⟨F, hFs, hFp, (by cases g <;> exact hFc),
    tsupport_mul_subset_right.trans hfsupp, ?_, hF, hDF, ?_⟩
  · intro hb π X
    dsimp only [F]
    rw [hG.2.1 π X, hfsym hb π X]
  · apply Prod.ext
    · apply Lp.ext
      filter_upwards [realOnJet_fst_coe hG
        (hf.toLp f, fun p => (hd p).toLp _), hf.coeFn_toLp, hF.coeFn_toLp]
        with X h1 h2 h3
      calc
        _ = (G X : ℂ) * hf.toLp f X := h1
        _ = F X := by rw [h2]
        _ = _ := h3.symm
    · funext p
      apply Lp.ext
      filter_upwards [realOnJet_snd_coe hG
        (hf.toLp f, fun p => (hd p).toLp _) p,
        (hd p).coeFn_toLp, hf.coeFn_toLp, (hDF p).coeFn_toLp]
        with X h1 h2 h3 h4
      rw [h1, h2, h3, h4, hder]

theorem realOnJet_mem_formDomain {g : Geometry} {r : ℝ} {j : ℕ}
    {O : Set Point} {b : Bool} {G : Config j → ℝ} (hG : multiplierValid g j G)
    {u : Jet g j} (hu : u ∈ formDomain g r j O b) :
    realOnJet hG u ∈ formDomain g r j O b := by
  obtain ⟨K, hK⟩ := hG.2.2.1
  obtain ⟨M, hM⟩ := hG.2.2.2
  have hsc (v : Scalar g j) : Tendsto
      (fun n => realOnScalar (ACAL40.smoothApproximation_valid hG n) v)
      atTop (𝓝 (realOnScalar hG v)) := by
    apply ACAL40.bounded_multiplier_tendsto
      (fun n => realMultiplier_memLp (ACAL40.smoothApproximation_valid hG n))
      (realMultiplier_memLp hG) ((abs_nonneg _).trans (hM 0)) _ _ v
    · intro n
      filter_upwards [] with X
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        ACAL40.smoothApproximation_bound hK.continuous hM n X
    · filter_upwards [] with X
      exact (Complex.continuous_ofReal.tendsto _).comp
        (ACAL40.smoothApproximation_tendsto hG X)
  have hdc (p : Direction j) (v : Scalar g j) : Tendsto
      (fun n => realDerivativeScalar (ACAL40.smoothApproximation_valid hG n) p v)
      atTop (𝓝 (realDerivativeScalar hG p v)) := by
    apply ACAL40.bounded_multiplier_tendsto
      (fun n => realMultiplier_derivative_memLp (ACAL40.smoothApproximation_valid hG n) p)
      (realMultiplier_derivative_memLp hG p) K.coe_nonneg _ _ v
    · intro n
      filter_upwards [] with X
      rw [Complex.norm_real]
      calc
        _ ≤ ‖fderiv ℝ (ACAL40.smoothApproximation G n) X‖ *
          ‖Pi.single p.1 (Pi.single p.2 (1 : ℝ))‖ := (fderiv ℝ _ X).le_opNorm _
        _ ≤ K := by simpa only [Pi.norm_single, norm_one, mul_one] using
          norm_fderiv_le_of_lipschitz ℝ (ACAL40.smoothApproximation_lipschitz hK n)
    · filter_upwards [ACAL40.smoothApproximation_derivative_tendsto hG
        (Pi.single p.1 (Pi.single p.2 1))] with X hX
      exact (Complex.continuous_ofReal.tendsto _).comp hX
  apply (formDomain_closed g r j O b).mem_of_tendsto
    ((hsc u.1).prodMk_nhds (tendsto_pi_nhds.mpr fun p => (hsc (u.2 p)).add (hdc p u.1)))
  apply Eventually.of_forall
  intro n
  apply map_mem_closure (realOnJet (ACAL40.smoothApproximation_valid hG n)).continuous hu
  intro v hv
  exact realOnJet_mem_smoothCore (ACAL40.smoothApproximation_valid hG n)
    (ACAL40.smoothApproximation_smooth hK.continuous n) hv

end SFLean.Full.W.CFD31
