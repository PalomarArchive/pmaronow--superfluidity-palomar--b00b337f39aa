module

public import SFLean.W.CC01.Energy.Fiber

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.CC01.Energy
open SFLean.Full.Operators SFLean.Full.Normal

def pointEnergy {n : ℕ} {L : Length} (u : TorusJet n L) (X : Configuration n L) : ℝ :=
  ∑ q : Direction n, ‖gradient u q X‖ ^ 2

def fiberEnergy {n : ℕ} {L : Length} (u : TorusJet (n + 1) L)
    (X : Configuration n L) : ℝ :=
  ∑ q : Direction (n + 1), ∫ y, ‖gradient u q (insert X y)‖ ^ 2 ∂singleLaw L

theorem pointEnergy_integrable {n : ℕ} {L : Length} (u : TorusJet n L) :
    Integrable (pointEnergy u) (torusLaw n L) := by
  apply integrable_finsetSum
  intro q _
  exact (Lp.memLp (gradient u q)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)

theorem integral_pointEnergy {n : ℕ} {L : Length} (u : TorusJet n L) :
    (∫ X, pointEnergy u X ∂torusLaw n L) = kinetic u := by
  change (∫ X, ∑ q : Direction n, ‖gradient u q X‖ ^ 2 ∂torusLaw n L) =
    ∑ q : Direction n, ‖gradient u q‖ ^ 2
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun q _ => (NIX037.l2_norm_sq _ (gradient u q)).symm
  · intro q _
    exact (Lp.memLp (gradient u q)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)

theorem fiber_square_integrable {n : ℕ} {L : Length} (u : TorusL2 (n + 1) L) :
    Integrable (fun X => ∫ y, ‖u (insert X y)‖ ^ 2 ∂singleLaw L) (torusLaw n L) := by
  let := NIX037.finite_single L
  let := NIX037.finite_torus n L
  have h := (Lp.memLp u).comp_measurePreserving (NIX003.insert_measurePreserving n L)
  exact (h.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).integral_prod_left

theorem fiberEnergy_integrable {n : ℕ} {L : Length} (u : TorusJet (n + 1) L) :
    Integrable (fiberEnergy u) (torusLaw n L) := by
  exact integrable_finsetSum _ fun q _ => fiber_square_integrable (gradient u q)

theorem integral_fiberEnergy {n : ℕ} {L : Length} (u : TorusJet (n + 1) L) :
    (∫ X, fiberEnergy u X ∂torusLaw n L) = kinetic u := by
  change (∫ X, ∑ q : Direction (n + 1), ∫ y,
      ‖gradient u q (insert X y)‖ ^ 2 ∂singleLaw L ∂torusLaw n L) =
    ∑ q : Direction (n + 1), ‖gradient u q‖ ^ 2
  rw [integral_finsetSum _ (fun q _ => fiber_square_integrable (gradient u q))]
  apply Finset.sum_congr rfl
  intro q _
  rw [NIX037.l2_norm_sq]
  exact (NIX025.integral_cons
    ((Lp.memLp (gradient u q)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))).symm

theorem energy_identity_of_real
    (hspectrum : OldSpectrumStatement) (hnorm : OrbitalNormalizationStatement)
    (hderiv : NormalizedDerivativeStatement) (hprod : TrialProductRuleStatement)
    {n : ℕ} (hn : 0 < n) (L : Length) {a : ℝ} (ha : 0 < a)
    (he : exclusion n L a < 1) (hne : (torusAllowed n L a).Nonempty)
    (k : ℕ) (p : Fin 3 → ℤ)
    (hr : ∀ᵐ Z ∂torusLaw (n + 1) L, ∀ c : Fin 3,
      (orbitalGradient n L a (0, c) Z).im = 0) :
    Integrable (fun X => ‖scalar (eigenJet n L a k) X‖ ^ 2 * orbitalEnergy n L a X)
      (torusLaw n L) ∧
    kinetic (trialJet n L a k p) = kinetic (eigenJet n L a k) + ‖momentum L p‖ ^ 2 +
      ∫ X, ‖scalar (eigenJet n L a k) X‖ ^ 2 * orbitalEnergy n L a X ∂torusLaw n L := by
  let u := eigenJet n L a k
  let t := trialJet n L a k p
  have hsum : ∀ᵐ X ∂torusLaw n L,
      fiberEnergy t X = pointEnergy u X +
        ‖scalar u X‖ ^ 2 * (orbitalEnergy n L a X + ‖momentum L p‖ ^ 2) :=
    trial_fiber_energy hnorm hderiv hprod hn L ha he hne k p hr
  have hu : Integrable (fun X => ‖scalar u X‖ ^ 2) (torusLaw n L) :=
    (Lp.memLp (scalar u)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hunit : (∫ X, ‖scalar u X‖ ^ 2 ∂torusLaw n L) = 1 := by
    rw [← NIX037.l2_norm_sq]
    have h := (hspectrum n hn L a ha hne).2.2.1.norm_eq_one k
    rw [h]
    norm_num
  have hweight_eq : (fun X => ‖scalar u X‖ ^ 2 * orbitalEnergy n L a X) =ᵐ[torusLaw n L]
      (fun X => fiberEnergy t X - pointEnergy u X - ‖scalar u X‖ ^ 2 * ‖momentum L p‖ ^ 2) := by
    filter_upwards [hsum] with X hX
    rw [hX]
    ring
  have hw : Integrable (fun X => ‖scalar u X‖ ^ 2 * orbitalEnergy n L a X)
      (torusLaw n L) :=
    (((fiberEnergy_integrable t).sub (pointEnergy_integrable u)).sub
      (hu.mul_const _)).congr hweight_eq.symm
  refine ⟨hw, ?_⟩
  have hint : (∫ X, fiberEnergy t X ∂torusLaw n L) =
      (∫ X, pointEnergy u X ∂torusLaw n L) +
      (∫ X, ‖scalar u X‖ ^ 2 * orbitalEnergy n L a X ∂torusLaw n L) +
      (∫ X, ‖scalar u X‖ ^ 2 * ‖momentum L p‖ ^ 2 ∂torusLaw n L) := by
    calc
      _ = ∫ X, pointEnergy u X + ‖scalar u X‖ ^ 2 * orbitalEnergy n L a X +
          ‖scalar u X‖ ^ 2 * ‖momentum L p‖ ^ 2 ∂torusLaw n L := by
        apply integral_congr_ae
        filter_upwards [hsum] with X hX
        rw [hX]
        ring
      _ = _ := by
        rw [integral_add
          (f := fun X => pointEnergy u X + ‖scalar u X‖ ^ 2 * orbitalEnergy n L a X)
          (g := fun X => ‖scalar u X‖ ^ 2 * ‖momentum L p‖ ^ 2)
          ((pointEnergy_integrable u).add hw) (hu.mul_const _),
          integral_add (pointEnergy_integrable u) hw]
  rw [integral_fiberEnergy, integral_pointEnergy, integral_mul_const, hunit, one_mul] at hint
  change kinetic t = kinetic u + ‖momentum L p‖ ^ 2 + _
  rw [hint]
  ring

end SFLean.Full.W.CC01.Energy
