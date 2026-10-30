module

public import SFLean.W.FRONT202O.Cut
public import SFLean.W.FRONT202O.TorusHeat
public import SFLean.W.ARM03.Hilbert
public import SFLean.W.THX001.FormBounds
public import OAI.Analysis.HardSphere.Geometry.AllowedProjection

@[expose] public section

/-! Proof of the torus core truncation. Each smooth periodic core function is
cut near its zero set. The cut functions lie in the native-region core, have
uniformly bounded graph norms and converge in L². A bounded lift gives a graph
limit in the native-region domain, which equals the original jet by uniqueness
of derivatives in the closed form domain. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.FRONT202O
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007 SFLean.Full.W.RESID320

theorem derivative_cutAt_bound {C : ℝ}
    (hC : ∀ ε : ℝ, 0 < ε → ∀ w, ‖fderiv ℝ (cutAt ε) w‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) {j : ℕ} {f : Config j → ℂ} (hf : Differentiable ℝ f)
    (p : Direction j) (X : Config j) :
    ‖derivative j (fun Y => cutAt ε (f Y)) p X‖ ≤ C * ‖derivative j f p X‖ := by
  unfold derivative
  have hc : DifferentiableAt ℝ (cutAt ε) (f X) :=
    (contDiff_cutAt ε).differentiable (by simp) _
  rw [show (fun Y => cutAt ε (f Y)) = cutAt ε ∘ f from rfl, fderiv_comp X hc (hf X),
    ContinuousLinearMap.comp_apply]
  exact ((fderiv ℝ (cutAt ε) (f X)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC ε hε _) (norm_nonneg _))

theorem TorusCoreTruncationStatement_holds :
    Contrib.FRONT202O.TorusCoreTruncationStatement := by
  intro L O u hu
  obtain ⟨C, hC0, hC⟩ := fderiv_cutAt_bound
  rcases hu with ⟨f, hf, hp, hc, hs, hb, hm, hd, rfl⟩
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  let F : ℕ → Config 1 → ℂ := fun n X => cutAt (cutScale n) (f X)
  have hFs : ∀ n, ContDiff ℝ ∞ (F n) := fun n => (contDiff_cutAt _).comp hf
  have hFp : ∀ n, periodic (.torus L) 1 (F n) := by
    intro n z X
    change cutAt (cutScale n) (f _) = cutAt (cutScale n) (f X)
    rw [hp z X]
  have hFsupp : ∀ n, tsupport (F n) ⊆
      allowed (.torus L) 0 1 (Contrib.RESID321.nativeRegion (.torus L) O) := by
    intro n X hX
    have hcl : IsClosed {Y : Config 1 | cutScale n ≤ ‖f Y‖} :=
      isClosed_le continuous_const (continuous_norm.comp hf.continuous)
    have hsub : Function.support (F n) ⊆ {Y | cutScale n ≤ ‖f Y‖} := by
      intro Y hY
      by_contra hlt
      have hlt' : ‖f Y‖ < cutScale n := lt_of_not_ge hlt
      exact hY (cutAt_eq_zero (cutScale_pos n) hlt'.le)
    have hX' : cutScale n ≤ ‖f X‖ := closure_minimal hsub hcl hX
    have hne : f X ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hX'
      linarith [cutScale_pos n]
    have hmem := RESID321.smooth_periodic_nonzero_mem_nativeRegion L O X f hf.continuous
      hp hs hne
    refine ⟨fun i => ?_, fun i k hik => absurd (Subsingleton.elim i k) hik⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact ⟨mem_univ _, hmem⟩
  have hFm : ∀ n, MemLp (F n) 2 (configLaw (.torus L) 1) := fun n =>
    hm.of_le (hFs n).continuous.aestronglyMeasurable
      (Eventually.of_forall fun X => norm_cutAt_le (cutScale_pos n) _)
  have hFdb : ∀ n p X, ‖derivative 1 (F n) p X‖ ≤ C * ‖derivative 1 f p X‖ :=
    fun n p X => derivative_cutAt_bound hC (cutScale_pos n) hfd p X
  have hFdc : ∀ n p, Continuous (derivative 1 (F n) p) := by
    intro n p
    unfold derivative
    exact ((hFs n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hFd : ∀ n p, MemLp (derivative 1 (F n) p) 2 (configLaw (.torus L) 1) := fun n p =>
    (hd p).of_le_mul (hFdc n p).aestronglyMeasurable (Eventually.of_forall (hFdb n p))
  let J : ℕ → Jet (.torus L) 1 := fun n =>
    ((hFm n).toLp (F n), fun p => (hFd n p).toLp (derivative 1 (F n) p))
  have hJ : ∀ n, J n ∈ formDomain (.torus L) 0 1
      (Contrib.RESID321.nativeRegion (.torus L) O) true := by
    intro n
    apply subset_closure
    refine ⟨F n, hFs n, hFp n, trivial, hFsupp n, fun _ π X => ?_, hFm n, hFd n, rfl⟩
    have hπ : (fun i => X (π i)) = X := by
      funext i
      exact congrArg X (Subsingleton.elim _ _)
    rw [hπ]
  let E := localHilbertForm (.torus L) (Contrib.RESID321.nativeRegion (.torus L) O)
  have : CompleteSpace E := (localHilbertForm_closed _ _).completeSpace_coe
  let A : E →L[ℂ] Scalar (.torus L) 1 :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction 1) => Scalar (.torus L) 1) none).comp
      E.subtypeL
  let v : ℕ → E := fun n => ⟨(jetEquiv (.torus L) 1).symm (J n), by
    change jetEquiv (.torus L) 1 ((jetEquiv (.torus L) 1).symm (J n)) ∈
      formDomain (.torus L) 0 1 (Contrib.RESID321.nativeRegion (.torus L) O) true
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hJ n⟩
  let S : ℝ := ‖hm.toLp f‖ ^ 2 + ∑ p, (C * ‖(hd p).toLp (derivative 1 f p)‖) ^ 2
  have hS : 0 ≤ S := by positivity
  have hbound : ∀ n, ‖v n‖ ≤ Real.sqrt S := by
    intro n
    apply (Real.le_sqrt (norm_nonneg _) hS).mpr
    have hn := ARM03.hilbert_norm_sq (.torus L) 1 ((jetEquiv (.torus L) 1).symm (J n))
    rw [ContinuousLinearEquiv.apply_symm_apply] at hn
    change ‖((jetEquiv (.torus L) 1).symm (J n) : HilbertJet (.torus L) 1)‖ ^ 2 ≤ S
    rw [hn]
    have h1 : ‖(hFm n).toLp (F n)‖ ≤ ‖hm.toLp f‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(hFm n).coeFn_toLp, hm.coeFn_toLp] with X h1 h2
      rw [h1, h2]
      exact norm_cutAt_le (cutScale_pos n) _
    have h2 : ∀ p, ‖(hFd n p).toLp (derivative 1 (F n) p)‖ ≤
        C * ‖(hd p).toLp (derivative 1 f p)‖ := by
      intro p
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(hFd n p).coeFn_toLp, (hd p).coeFn_toLp] with X h1 h2
      rw [h1, h2]
      exact hFdb n p X
    change ‖(hFm n).toLp (F n)‖ ^ 2 +
      ∑ p, ‖(hFd n p).toLp (derivative 1 (F n) p)‖ ^ 2 ≤ S
    apply add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    exact Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (h2 p) 2
  have hlim : Tendsto (fun n => A (v n)) atTop (𝓝 (hm.toLp f)) :=
    toLp_tendsto_of_le hFm hm (fun n X => norm_cutAt_le (cutScale_pos n) _)
      (ae_of_all _ fun X => cutAt_tendsto (f X))
  obtain ⟨w, -, hw⟩ := OAI.HardSphere.exists_bounded_lift_of_tendsto A v hbound hlim
  have hwR : jetEquiv (.torus L) 1 (w : HilbertJet (.torus L) 1) ∈
      formDomain (.torus L) 0 1 (Contrib.RESID321.nativeRegion (.torus L) O) true := w.property
  have hwO : jetEquiv (.torus L) 1 (w : HilbertJet (.torus L) 1) ∈
      formDomain (.torus L) 0 1 O true :=
    closure_mono (smoothCore_torus_mono L (RESID321.nativeRegion_subset _ O)) hwR
  have huO : ((hm.toLp f, fun p => (hd p).toLp (derivative 1 f p)) : Jet (.torus L) 1) ∈
      formDomain (.torus L) 0 1 O true :=
    subset_closure ⟨f, hf, hp, hc, hs, hb, hm, hd, rfl⟩
  have he := THX001.form_scalar_injOn (.torus L) 0 1 O true hwO huO hw
  rw [← he]
  exact hwR

end SFLean.Full.W.FRONT202O
