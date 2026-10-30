module

public import SFLean.Full.Contrib.RESID214.CompanionPair
public import SFLean.W.RESID02.HalfKernelSandwich
public import SFLean.W.ENW016.BasisIndependence
public import SFLean.W.ACAL43.Reference

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators ENNReal Topology ComplexOrder

namespace SFLean.Full.W.RESID214
open SFLean.Full.Entropy SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.RESID214 SFLean.Full.W.ACAL43

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positive_root_eigenvector (B : H →L[ℂ] H) (hB : B.IsPositive)
    {x : H} {w : ℝ} (he : B (B x) = (w : ℂ) • x) :
    B x = (Real.sqrt w : ℂ) • x := by
  have hA : (B.comp B).IsPositive := by
    have ha : B.adjoint = B := hB.isSelfAdjoint
    simpa only [ha] using ContinuousLinearMap.isPositive_adjoint_comp_self B
  have hs : CFC.sqrt (B.comp B) = B :=
    CFC.sqrt_unique rfl (ContinuousLinearMap.nonneg_iff_isPositive.mpr hB)
  rw [← hs, CFC.sqrt_eq_real_sqrt _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr hA),
    cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
  exact SFLean.Full.W.ENW016.cfc_real_apply_eigenvector hA.isSymmetric he
    Real.sqrt Real.continuous_sqrt

theorem gibbs_root_eigenvector (p : Parameters) (d : ThermalData p.geometry)
    (hp : parametersValid p)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (A B : Scalar p.geometry p.N →L[ℂ] Scalar p.geometry p.N)
    (hB : B.IsPositive) (hBB : B.comp B = A)
    (hA : ∀ u v, inner ℂ u (A v) = statePair (gibbs p d p.N (fun _ => 0)) u v)
    (n : ℕ) : B (d.eigenjet p.N (fun _ => 0) n).1 =
      (Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight n) : ℂ) •
        (d.eigenjet p.N (fun _ => 0) n).1 := by
  apply positive_root_eigenvector B hB
  have hv := (hd.1 p.N hp.2.1 hd.2.2.2.2 (fun _ => 0) zero_boundedField).2.2.1
  change (B.comp B) _ = _
  rw [hBB]
  apply ext_inner_left ℂ
  intro u
  rw [hA, inner_smul_right]
  change (∑' l, ((gibbs p d p.N (fun _ => 0)).weight l : ℂ) *
    inner ℂ u (d.eigenjet p.N (fun _ => 0) l).1 *
    inner ℂ (d.eigenjet p.N (fun _ => 0) l).1
      (d.eigenjet p.N (fun _ => 0) n).1) = _
  rw [tsum_eq_single n]
  · simp [inner_self_eq_norm_sq_to_K, hv.norm_eq_one]
  · intro l hln
    simp [hv.inner_eq_zero hln]

set_option maxHeartbeats 800000 in
theorem CompanionEigenPairStatement_holds : CompanionEigenPairStatement := by
  intro p d hp hd hhalf G hG _hsym hfinite τ hτ hc m n
  have := SFLean.Full.W.THX002.configLaw_sigmaFinite p.geometry p.N
  have hγ := (hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) zero_boundedField).2.1
  have hsγ : spectralStateValid (gibbs p d p.N (fun _ => 0)) :=
    ⟨hγ.1, hγ.2.1, fun k hk => (hγ.2.2.1 k hk).2, hγ.2.2.2⟩
  have hsτ : spectralStateValid τ :=
    ⟨hτ.1, hτ.2.1, fun k hk => (hτ.2.2.1 k hk).2, hτ.2.2.2⟩
  obtain ⟨A, B, hB, hBB, hA, hKpair⟩ := hhalf
  let K : Config p.N × Config p.N → ℂ :=
    fun Q => halfKernel (gibbs p d p.N (fun _ => 0)) Q.1 Q.2
  let w : Config p.N → ℂ := fun X => (Real.exp (2 * G X) : ℂ)
  have hK : Measurable K := SFLean.Full.W.RESID02.halfKernel_measurable _ _ _
  have hK2 : MemLp K 2 ((configLaw p.geometry p.N).prod (configLaw p.geometry p.N)) :=
    SFLean.Full.W.RESID02.halfKernel_memLp hsγ
  have hw : Measurable w := (hG.const_mul 2).exp.complex_ofReal
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ X, G X ≤ M := by
    obtain ⟨M, hM⟩ := hfinite.bddAbove
    exact ⟨M, fun X => hM ⟨X, rfl⟩⟩
  have hwbound (X : Config p.N) : ‖w X‖ ≤ Real.exp (2 * M) := by
    simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [hM X])
  have he : ∀ᵐ Q ∂(configLaw p.geometry p.N).prod (configLaw p.geometry p.N),
      stateKernel τ Q.1 Q.2 =
        (∫ z, K (Q.1, z) * w z * K (z, Q.2) ∂configLaw p.geometry p.N) /
          (tiltMoment p d G : ℂ) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (SFLean.Full.W.THX002.stateKernel_measurable τ)
      ((SFLean.Full.W.RESID02.kernel_composition_measurable hK hw).div_const _))).mpr
    filter_upwards [hc] with X hX
    filter_upwards [hX] with Y hY
    exact hY.2
  let u := (d.eigenjet p.N (fun _ => 0) m).1
  let v := (d.eigenjet p.N (fun _ => 0) n).1
  have hBu := gibbs_root_eigenvector p d hp hd A B hB hBB hA m
  have hBv := gibbs_root_eigenvector p d hp hd A B hB hBB hA n
  calc
    statePair τ u v =
        (∫ Q : Config p.N × Config p.N, star (u Q.1) *
          (∫ z, K (Q.1, z) * w z * K (z, Q.2) ∂configLaw p.geometry p.N) * v Q.2
          ∂(configLaw p.geometry p.N).prod (configLaw p.geometry p.N)) /
          (tiltMoment p d G : ℂ) := by
      rw [SFLean.Full.W.THX002.statePair_kernel_integral hsτ, ← integral_div]
      apply integral_congr_ae
      filter_upwards [he] with Q hQ
      rw [hQ]
      ring
    _ = (∫ z, star (B u z) * w z * B v z ∂configLaw p.geometry p.N) /
        (tiltMoment p d G : ℂ) := by
      rw [SFLean.Full.W.RESID02.kernel_sandwich_pair hK hK2
        (SFLean.Full.W.RESID02.halfKernel_star _) B hKpair hw (Real.exp (2 * M)) hwbound]
    _ = _ := by
      congr 1
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul
        (Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight m) : ℂ) u,
        Lp.coeFn_smul (Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight n) : ℂ) v]
        with X hXm hXn
      rw [hBu, hBv, hXm, hXn]
      simp only [Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
        Complex.conj_ofReal, u, v, w]
      ring

end SFLean.Full.W.RESID214
