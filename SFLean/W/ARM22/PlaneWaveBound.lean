module

public import SFLean.W.ARM22.Synthesis

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

namespace SFLean.Full.W.ARM22
open SFLean.Full.Thermal.Energy

theorem adjoint_bound_of_synthesis {I H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (s : Finset I) (A : I → H →L[ℂ] K)
    (hb : ∀ v : I → H, ‖∑ k ∈ s, A k (v k)‖^2 ≤ 4 * ∑ k ∈ s, ‖v k‖^2)
    (u : K) : ∑ k ∈ s, ‖(A k).adjoint u‖^2 ≤ 4 * ‖u‖^2 := by
  classical
  let v (k : I) := (A k).adjoint u
  let w : K := ∑ k ∈ s, A k (v k)
  let S : ℝ := ∑ k ∈ s, ‖v k‖^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hw : ‖w‖^2 ≤ 4*S := hb v
  have he : (inner ℂ w u).re = S := by
    change (inner ℂ (∑ k ∈ s, A k (v k)) u).re = _
    rw [sum_inner, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp only [← RCLike.ofReal_pow]
    rfl
  have hcs : S ≤ ‖w‖*‖u‖ := by
    rw [← he]
    exact re_inner_le_norm (𝕜 := ℂ) w u
  have hsq : S^2 ≤ ‖w‖^2 * ‖u‖^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hS hcs 2
  have hmul := mul_le_mul_of_nonneg_right hw (sq_nonneg ‖u‖)
  change S ≤ 4*‖u‖^2
  by_cases hzero : S = 0
  · rw [hzero]
    positivity
  · have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    apply (mul_le_mul_iff_left₀ hpos).mp
    nlinarith

theorem PlaneWaveBoundStatement_holds : SFLean.Full.Contrib.ARM.PlaneWaveBoundStatement := by
  intro q _ j hj f hlat hins
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hfreq : ∀ k ∈ f.frequencies, ∃ m : Fin 3 → ℤ,
      ∀ c, k c = 2*Real.pi*(m c : ℝ)/(SFLean.Full.Contrib.SUPT.length q).val := by
    obtain ⟨l, _, hperiod, hmodes⟩ := hlat
    change l = (SFLean.Full.Contrib.SUPT.length q).val at hperiod
    subst l
    exact fun k hk => (hmodes k hk).2
  have hreal : ∀ k ∈ f.frequencies,
      ∀ v : Scalar (.torus (SFLean.Full.Contrib.SUPT.length q)) n,
      ∀ᵐ Y ∂configLaw (.torus (SFLean.Full.Contrib.SUPT.length q)) (n+1),
        f.insertion k v Y = v (Fin.tail Y) *
          (normalizedOrbital (.torus (SFLean.Full.Contrib.SUPT.length q))
            (radius (SFLean.Full.Contrib.ARM.energyParameters q))
            (SFLean.Full.W.THW051.torusOrbital (SFLean.Full.Contrib.SUPT.length q))
            (Fin.tail Y) (Y 0) : ℂ) * phase k (Y 0) := by
    intro k hk v
    simpa only [Fin.cast_refl, Function.comp_id, phase,
      SFLean.Full.Contrib.ARM.energyParameters] using hins n rfl k hk v
  intro u
  have hb := adjoint_bound_of_synthesis f.frequencies f.insertion
    (insertion_synthesis_norm_sq (SFLean.Full.Contrib.SUPT.length q)
      (radius (SFLean.Full.Contrib.ARM.energyParameters q)) n f hfreq hreal) u
  exact hb.trans (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 16)
    (sq_nonneg ‖u‖))

end SFLean.Full.W.ARM22
