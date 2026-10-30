module

public import SFLean.W.WETA.GaussianMajorant
public import SFLean.Full.Contrib.SUPT.Residuals

@[expose] public section

noncomputable section
namespace SFLean.Full.W.WETA
open SFLean.Full.Thermal.Slab

theorem GaussianEtaStatement_holds : SFLean.Full.Contrib.SUPT.GaussianEtaStatement := by
  intro k hk L _hL
  have hC : 0 < k.C := hk.1
  have hs := etaEnvelope_summable k L
  refine ⟨∑' n, etaEnvelope k L n, ?_, ?_⟩
  · apply hs.tsum_pos (etaEnvelope_nonneg k L hC.le) 0
    unfold etaEnvelope polynomialEnvelope
    positivity
  · intro q E lam hq hlam hlamL
    rcases hq with ⟨_hg, _hN, _hV, hD, _ha, _hT, ht, ht1, _hdelta⟩
    have heps : 0 ≤ epsilon k q E :=
      (epsilon_pos k q E hk ht (by linarith)).le
    have hn0 : ∀ n, 0 ≤ eta k q E lam n :=
      fun n => eta_nonneg k q E lam n hC.le hlam.le heps
    let f : ℕ → ℝ := fun n => etaEnvelope k L n * lam * epsilon k q E^(1/3:ℝ)
    have hsf : Summable f := (hs.mul_right lam).mul_right _
    have hwle : ∀ n : ℕ, ((n:ℝ)+1)^3*eta k q E lam n ≤ f n :=
      fun n => weighted_eta_le_envelope k q E L lam n hC.le hk.2.1 ht ht1
        hlam.le hlamL heps
    have hw0 : ∀ n : ℕ, 0 ≤ ((n:ℝ)+1)^3*eta k q E lam n := by
      intro n
      exact mul_nonneg (by positivity) (hn0 n)
    have hsw := hsf.of_nonneg_of_le hw0 hwle
    have hule : ∀ n : ℕ, eta k q E lam n ≤ ((n:ℝ)+1)^3*eta k q E lam n := by
      intro n
      have hn1 : (1:ℝ) ≤ (n:ℝ)+1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      have hw1 : (1:ℝ) ≤ ((n:ℝ)+1)^3 := one_le_pow₀ hn1
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw1 (hn0 n)
    have hsu := hsw.of_nonneg_of_le hn0 hule
    have hsum : (∑' n, f n) = (∑' n, etaEnvelope k L n)*lam*epsilon k q E^(1/3:ℝ) := by
      dsimp only [f]
      rw [tsum_mul_right, tsum_mul_right]
    refine ⟨hsu, hsw, ?_, ?_⟩
    · exact (hsw.tsum_le_tsum hwle hsf).trans_eq hsum
    · exact (hsu.tsum_le_tsum (fun n => (hule n).trans (hwle n)) hsf).trans_eq hsum

end SFLean.Full.W.WETA
