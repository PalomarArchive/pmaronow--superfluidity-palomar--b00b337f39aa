module

public import SFLean.Full.Normal.TrialNodes
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.NIX028

open SFLean.Full.Operators SFLean.Full.Normal

theorem TrialEnergyAssemblyStatement_holds : SFLean.Full.Normal.TrialEnergyAssemblyStatement := by
  intro hs hi ho n hn L a ha he hne k p
  have hs' := hs n hn L a ha hne
  have hnorm := hs'.2.2.1.norm_eq_one k
  have hdiag := hs'.2.2.2.2.2 k (eigenJet n L a k) (hs'.2.1 k)
  have hpair : kineticPair (eigenJet n L a k) (eigenJet n L a k) =
      (kinetic (eigenJet n L a k) : ℂ) := by
    simp [kineticPair, kinetic, inner_self_eq_norm_sq_to_K]
  rw [hpair, inner_self_eq_one_of_norm_eq_one hnorm, mul_one] at hdiag
  have hkin := Complex.ofReal_injective hdiag
  obtain ⟨hint, henergy⟩ := hi n hn L a ha he hne k p
  have hsq : Integrable (fun X => ‖scalar (eigenJet n L a k) X‖ ^ 2)
      (torusLaw n L) := by
    exact (Lp.memLp (scalar (eigenJet n L a k))).integrable_norm_pow (by norm_num)
  have hunit : (∫ X, ‖scalar (eigenJet n L a k) X‖ ^ 2 ∂torusLaw n L) = 1 := by
    have hh := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hnorm
    rw [L2.inner_def] at hh
    simp_rw [inner_self_eq_norm_sq_to_K] at hh
    have hc : ((∫ X, ‖scalar (eigenJet n L a k) X‖ ^ 2 ∂torusLaw n L : ℝ) : ℂ) = 1 := by
      rw [← integral_complex_ofReal]
      convert hh using 1
      push_cast
      rfl
    exact_mod_cast hc
  have hbound : (∫ X, ‖scalar (eigenJet n L a k) X‖ ^ 2 * orbitalEnergy n L a X
      ∂torusLaw n L) ≤ gradientCost n L a := by
    calc
      _ ≤ ∫ X, ‖scalar (eigenJet n L a k) X‖ ^ 2 * gradientCost n L a
          ∂torusLaw n L := by
        apply integral_mono_ae hint (hsq.mul_const _)
        filter_upwards [ho n L a ha he] with X hX
        exact mul_le_mul_of_nonneg_left hX (sq_nonneg _)
      _ = gradientCost n L a := by rw [integral_mul_const, hunit, one_mul]
  rw [henergy, hkin]
  exact add_le_add_right hbound _

end SFLean.Full.W.NIX028
