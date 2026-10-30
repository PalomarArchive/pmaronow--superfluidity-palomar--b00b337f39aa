module

public import SFLean.Full.Thermal.Sandwich.Comparison
public import SFLean.Full.Entropy.Vendor.EntropyOperator

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder

namespace SFLean.Full.W.SDX007

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem heat_series_summable (K : Hamiltonian H I) (hK : HeatRegular K)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun i => (Real.exp (-t * K.energy i) : ℂ) •
      InnerProductSpace.rankOne ℂ (K.basis i) (K.basis i)) := by
  refine (hK.2 t ht).of_norm_bounded fun i => ?_
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), InnerProductSpace.norm_rankOne,
    K.basis.orthonormal.norm_eq_one, mul_one]
  exact le_rfl

theorem heat_basis (K : Hamiltonian H I) (hK : HeatRegular K)
    {t : ℝ} (ht : 0 < t) (i : I) :
    heat K t (K.basis i) = (Real.exp (-t * K.energy i) : ℂ) • K.basis i := by
  classical
  rw [heat, ite_eq_right ht.ne']
  apply ((heat_series_summable K hK ht).hasSum.mapL
    (ContinuousLinearMap.apply ℂ H (K.basis i))).unique
  convert hasSum_ite_eq i ((Real.exp (-t * K.energy i) : ℂ) • K.basis i) using 1
  funext j
  simp only [ContinuousLinearMap.apply_apply, smul_apply,
    InnerProductSpace.rankOne_apply]
  rw [orthonormal_iff_ite.mp K.basis.orthonormal]
  by_cases hji : j = i
  · subst j
    simp
  · simp [hji]

theorem heat_positive (K : Hamiltonian H I) {t : ℝ} (ht : 0 < t) :
    (heat K t).IsPositive := by
  rw [heat, ite_eq_right ht.ne']
  apply ContinuousLinearMap.nonneg_iff_isPositive.mp
  apply tsum_nonneg
  intro i
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((InnerProductSpace.isPositive_rankOne_self (K.basis i)).smul_of_nonneg
      (by exact_mod_cast (Real.exp_nonneg (-t * K.energy i))))

theorem rpow_basis {T : H →L[ℂ] H} (hT : T.IsPositive)
    {x : H} {r q : ℝ} (he : T x = (r : ℂ) • x) (hq : 0 ≤ q) :
    CFC.rpow T q x = ((r ^ q : ℝ) : ℂ) • x := by
  have hc : CFC.rpow T q = cfc (fun s : ℝ => s ^ q) T :=
    CFC.rpow_eq_cfc_real (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
  rw [hc, cfc_real_eq_complex _ hT.isSelfAdjoint]
  have hf : Continuous (fun z : ℂ => ((z.re ^ q : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hq).comp Complex.continuous_re)
  simpa only [Complex.ofReal_re] using
    SFLean.Full.Entropy.Vendor.QuantumTrace.cfc_apply_eigenvector hT.isSymmetric he _ hf.continuousOn

theorem HeatPowerTraceStatement_holds (K : Hamiltonian H I) :
    SFLean.Full.Thermal.Sandwich.HeatPowerTraceStatement K := by
  intro hK β δ hδ hδβ
  have ht : 0 < β - δ := sub_pos.mpr hδβ
  have hβ : 0 < β := hδ.trans hδβ
  have hq : 0 ≤ β / (β - δ) := (div_pos hβ ht).le
  have hpos := heat_positive K ht
  have hd (i : I) :
      diagonal K.basis (CFC.rpow (heat K (β - δ)) (β / (β - δ))) i =
        Real.exp (-β * K.energy i) := by
    rw [diagonal, rpow_basis hpos (heat_basis K hK ht i) hq, inner_smul_right]
    simp only [inner_self_eq_norm_sq_to_K, K.basis.orthonormal.norm_eq_one,
      RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_re]
    rw [← Real.exp_mul]
    congr 1
    field_simp
  refine ⟨hpos, ?_, ?_⟩
  · change Summable (fun i => diagonal K.basis
      (CFC.rpow (heat K (β - δ)) (β / (β - δ))) i)
    simpa only [hd] using hK.2 β hβ
  · change (∑' i, diagonal K.basis (CFC.rpow (heat K (β - δ)) (β / (β - δ))) i) = _
    simp only [hd, heatTrace]

end SFLean.Full.W.SDX007
