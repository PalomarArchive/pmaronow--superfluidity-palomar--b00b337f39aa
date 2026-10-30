module

public import SFLean.W.ACAL40.Limits

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID228
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem real_memLp_top {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) :
    MemLp (fun X => (G X : ℂ)) ∞ (configLaw g j) := by
  obtain ⟨_, _, ⟨L, hL⟩, M, hM⟩ := hG
  exact memLp_top_of_bound hL.continuous.measurable.complex_ofReal.aestronglyMeasurable M
    (Eventually.of_forall fun X => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM X)

theorem real_derivative_bound {j : ℕ} {G : Config j → ℝ} {L : NNReal}
    (hL : LipschitzWith L G) (p : Direction j) (X : Config j) :
    ‖((fderiv ℝ G X (Pi.single p.1 (Pi.single p.2 1)) : ℝ) : ℂ)‖ ≤ L := by
  rw [Complex.norm_real]
  calc
    _ ≤ ‖fderiv ℝ G X‖ * ‖Pi.single p.1 (Pi.single p.2 (1 : ℝ))‖ :=
      (fderiv ℝ G X).le_opNorm _
    _ ≤ L := by
      simpa only [Pi.norm_single, norm_one, mul_one] using norm_fderiv_le_of_lipschitz ℝ hL

theorem real_derivative_memLp_top {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (p : Direction j) :
    MemLp (fun X => ((fderiv ℝ G X
      (Pi.single p.1 (Pi.single p.2 1)) : ℝ) : ℂ)) ∞ (configLaw g j) := by
  obtain ⟨L, hL⟩ := hG.2.2.1
  exact memLp_top_of_bound
    (measurable_fderiv_apply_const ℝ G _).complex_ofReal.aestronglyMeasurable L
    (Eventually.of_forall (real_derivative_bound hL p))

def realOnScalar {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) : Scalar g j →L[ℂ] Scalar g j :=
  OAI.L2Multiplier.clm _ (real_memLp_top hG)

def realDerivativeScalar {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (p : Direction j) : Scalar g j →L[ℂ] Scalar g j :=
  OAI.L2Multiplier.clm _ (real_derivative_memLp_top hG p)

def realOnJet {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) : Jet g j →L[ℂ] Jet g j :=
  ((realOnScalar hG).comp (.fst ℂ _ _)).prod (.pi fun p =>
    (realOnScalar hG).comp ((ContinuousLinearMap.proj p).comp (.snd ℂ _ _)) +
    (realDerivativeScalar hG p).comp (.fst ℂ _ _))

theorem realOnScalar_coe {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Scalar g j) :
    realOnScalar hG u =ᵐ[configLaw g j] fun X => (G X : ℂ) * u X :=
  OAI.L2Multiplier.coe_clm _ _ u

theorem realDerivativeScalar_coe {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (p : Direction j) (u : Scalar g j) :
    realDerivativeScalar hG p u =ᵐ[configLaw g j] fun X =>
      ((fderiv ℝ G X (Pi.single p.1 (Pi.single p.2 1)) : ℝ) : ℂ) * u X :=
  OAI.L2Multiplier.coe_clm _ _ u

theorem derivative_real_mul {j : ℕ} {G : Config j → ℝ} {f : Config j → ℂ}
    {X : Config j} (hG : DifferentiableAt ℝ G X) (hf : DifferentiableAt ℝ f X)
    (q : Direction j) :
    derivative j (fun Y => (G Y : ℂ) * f Y) q X =
      (G X : ℂ) * derivative j f q X +
        ((fderiv ℝ G X (Pi.single q.1 (Pi.single q.2 1)) : ℝ) : ℂ) * f X := by
  have hreal := Complex.ofRealCLM.hasFDerivAt.comp X hG.hasFDerivAt
  have hd := hreal.mul hf.hasFDerivAt
  simp only [Function.comp_def, Complex.ofRealCLM_apply, Pi.mul_def] at hd
  unfold derivative
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  ring

theorem realOnJet_mem_smoothCore {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {boson : Bool} {G : Config j → ℝ} (hG : multiplierValid g j G)
    (hGs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) G) {u : Jet g j}
    (hu : u ∈ smoothCore g r j O boson) :
    realOnJet hG u ∈ smoothCore g r j O boson := by
  obtain ⟨f, hfs, hfper, hfc, hfsupp, hfsym, hf, hd, rfl⟩ := hu
  let F : Config j → ℂ := fun X => (G X : ℂ)*f X
  have hFs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F :=
    (Complex.ofRealCLM.contDiff.comp hGs).mul hfs
  have hFper : periodic g j F := by
    cases g with
    | container U => trivial
    | torus L =>
      intro z X
      have hGX : G (fun i c => X i c + L.val * (z i c : ℝ)) = G X :=
        Complex.ofReal_injective (hG.1 z X)
      dsimp [F]
      rw [hGX, hfper z X]
  have hFc : match g with | .torus _ => True | .container _ => HasCompactSupport F := by
    cases g with
    | torus L => trivial
    | container U => exact hfc.mul_left
  have hFsupp : tsupport F ⊆ allowed g r j O :=
    tsupport_mul_subset_right.trans hfsupp
  have hFsym : boson = true → symmetric j F := by
    intro hb π X
    dsimp [F]
    rw [hG.2.1 π X, hfsym hb π X]
  have hF : MemLp F 2 (configLaw g j) := (real_memLp_top hG).mul hf
  have hder (q : Direction j) : derivative j F q = fun X =>
      (G X : ℂ) * derivative j f q X +
        ((fderiv ℝ G X (Pi.single q.1 (Pi.single q.2 1)) : ℝ) : ℂ) * f X := by
    funext X
    exact derivative_real_mul (hGs.differentiable (by simp) X)
      (hfs.differentiable (by simp) X) q
  have hDF : ∀ q, MemLp (derivative j F q) 2 (configLaw g j) := by
    intro q
    rw [hder q]
    exact ((real_memLp_top hG).mul (hd q)).add ((real_derivative_memLp_top hG q).mul hf)
  refine ⟨F, hFs, hFper, (by cases g <;> exact hFc), hFsupp, hFsym, hF, hDF, ?_⟩
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [realOnScalar_coe hG (hf.toLp f), hf.coeFn_toLp, hF.coeFn_toLp]
      with X h1 h2 h3
    change realOnScalar hG (hf.toLp f) X = _
    rw [h1, h2, h3]
  · funext q
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (realOnScalar hG ((hd q).toLp (derivative j f q)))
      (realDerivativeScalar hG q (hf.toLp f)),
      realOnScalar_coe hG ((hd q).toLp (derivative j f q)),
      realDerivativeScalar_coe hG q (hf.toLp f),
      (hd q).coeFn_toLp, hf.coeFn_toLp, (hDF q).coeFn_toLp] with X ha h1 h2 h3 h4 h5
    change (realOnScalar hG ((hd q).toLp (derivative j f q)) +
      realDerivativeScalar hG q (hf.toLp f)) X = _
    rw [ha, Pi.add_apply, h1, h2, h3, h4, h5, hder q]

theorem realOnJet_mem_domain_of_smooth {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {boson : Bool} {G : Config j → ℝ} (hG : multiplierValid g j G)
    (hGs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) G) {u : Jet g j}
    (hu : u ∈ formDomain g r j O boson) :
    realOnJet hG u ∈ formDomain g r j O boson := by
  apply map_mem_closure (realOnJet hG).continuous hu
  intro v hv
  exact realOnJet_mem_smoothCore hG hGs hv

theorem realOnScalar_tendsto {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Scalar g j) :
    Tendsto (fun n => realOnScalar (ACAL40.smoothApproximation_valid hG n) u) atTop
      (𝓝 (realOnScalar hG u)) := by
  obtain ⟨L, hL⟩ := hG.2.2.1
  obtain ⟨M, hM⟩ := hG.2.2.2
  apply ACAL40.bounded_multiplier_tendsto
    (fun n => real_memLp_top (ACAL40.smoothApproximation_valid hG n)) (real_memLp_top hG)
    (C := M) ((abs_nonneg (G 0)).trans (hM 0)) _ _ u
  · intro n
    exact Eventually.of_forall fun X => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        ACAL40.smoothApproximation_bound hL.continuous hM n X
  · exact Eventually.of_forall fun X =>
      (Complex.continuous_ofReal.tendsto _).comp (ACAL40.smoothApproximation_tendsto hG X)

theorem realDerivativeScalar_tendsto {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (p : Direction j) (u : Scalar g j) :
    Tendsto (fun n => realDerivativeScalar (ACAL40.smoothApproximation_valid hG n) p u)
      atTop (𝓝 (realDerivativeScalar hG p u)) := by
  obtain ⟨L, hL⟩ := hG.2.2.1
  apply ACAL40.bounded_multiplier_tendsto
    (fun n => real_derivative_memLp_top (ACAL40.smoothApproximation_valid hG n) p)
    (real_derivative_memLp_top hG p) L.coe_nonneg _ _ u
  · intro n
    exact Eventually.of_forall (real_derivative_bound (ACAL40.smoothApproximation_lipschitz hL n) p)
  · filter_upwards [ACAL40.smoothApproximation_derivative_tendsto hG
      (Pi.single p.1 (Pi.single p.2 1))] with X hX
    exact (Complex.continuous_ofReal.tendsto _).comp hX

theorem realOnJet_tendsto {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Jet g j) :
    Tendsto (fun n => realOnJet (ACAL40.smoothApproximation_valid hG n) u) atTop
      (𝓝 (realOnJet hG u)) := by
  apply Tendsto.prodMk_nhds
  · exact realOnScalar_tendsto hG u.1
  · exact tendsto_pi_nhds.mpr fun p =>
      (realOnScalar_tendsto hG (u.2 p)).add (realDerivativeScalar_tendsto hG p u.1)

theorem realOnJet_mem_formDomain {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {boson : Bool} {G : Config j → ℝ} (hG : multiplierValid g j G)
    {u : Jet g j} (hu : u ∈ formDomain g r j O boson) :
    realOnJet hG u ∈ formDomain g r j O boson := by
  obtain ⟨L, hL⟩ := hG.2.2.1
  apply (formDomain_closed g r j O boson).mem_of_tendsto (realOnJet_tendsto hG u)
  exact Eventually.of_forall fun n => realOnJet_mem_domain_of_smooth
    (ACAL40.smoothApproximation_valid hG n) (ACAL40.smoothApproximation_smooth hL.continuous n) hu

end SFLean.Full.W.RESID228
