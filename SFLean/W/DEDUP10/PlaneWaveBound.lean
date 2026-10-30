module

public import SFLean.W.DEDUP10.Synthesis

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

namespace SFLean.Full.W.DEDUP10
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.ARM22 (phase)

theorem adjoint_bound_of_synthesis {I H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (s : Finset I) (A : I → H →L[ℂ] K) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ v : I → H, ‖∑ k ∈ s, A k (v k)‖^2 ≤ C * ∑ k ∈ s, ‖v k‖^2)
    (u : K) : ∑ k ∈ s, ‖(A k).adjoint u‖^2 ≤ C * ‖u‖^2 := by
  classical
  let v (k : I) := (A k).adjoint u
  let w : K := ∑ k ∈ s, A k (v k)
  let S : ℝ := ∑ k ∈ s, ‖v k‖^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hw : ‖w‖^2 ≤ C*S := hb v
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
  change S ≤ C*‖u‖^2
  by_cases hzero : S = 0
  · rw [hzero]
    exact mul_nonneg hC (sq_nonneg _)
  · have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    apply (mul_le_mul_iff_left₀ hpos).mp
    nlinarith

theorem PlaneWaveBoundStatement_holds :
    SFLean.Full.Contrib.DEDUP.PlaneWaveBoundStatement := by
  intro p hp j hj l hbox f hlat w hw hb _ hins
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hreal : ∀ k ∈ f.frequencies, ∀ v : Scalar p.geometry n,
      ∀ᵐ Y ∂configLaw p.geometry (n+1),
        f.insertion k v Y = v (Fin.tail Y) *
          (normalizedOrbital p.geometry (radius p) w (Fin.tail Y) (Y 0) : ℂ) *
            phase k (Y 0) := by
    intro k hk v
    simpa only [Fin.cast_refl, Function.comp_id, phase] using hins n rfl k hk v
  intro u
  have hC : 0 ≤ 8*l^3/size p.geometry :=
    (div_pos (mul_pos (by norm_num) (pow_pos hbox.1 3)) hp.1.2).le
  exact adjoint_bound_of_synthesis f.frequencies f.insertion _ hC
    (insertion_synthesis_norm_sq p.geometry hp.1.2 (radius p) w hw hb n l hbox f
      hlat hreal) u

end SFLean.Full.W.DEDUP10
