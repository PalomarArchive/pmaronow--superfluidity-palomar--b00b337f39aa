module

public import SFLean.W.NIX027.FiberAlgebra
public import SFLean.W.NIX003.Orbital
public import SFLean.W.NIX037.FiberMeasure
public import SFLean.W.NIX025.Support

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.CC01.Energy
open SFLean.Full.Operators SFLean.Full.Normal

theorem sum_directions {n : ℕ} (f : Direction (n + 1) → ℝ) :
    (∑ q, f q) = (∑ c : Fin 3, f (0, c)) +
      ∑ q : Direction n, f (q.1.succ, q.2) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
  congr 1
  exact (Fintype.sum_prod_type (fun q : Direction n => f (q.1.succ, q.2))).symm

theorem sum_direction_energy {n : ℕ} (t d : Direction (n + 1) → ℝ)
    (v : Direction n → ℝ) (r : Fin 3 → ℝ) (s : ℝ)
    (hold : ∀ q : Direction n, t (q.1.succ, q.2) = v q + s * d (q.1.succ, q.2))
    (hnew : ∀ c : Fin 3, t (0, c) = s * (d (0, c) + r c)) :
    (∑ q, t q) = (∑ q, v q) + s * ((∑ q, d q) + ∑ c, r c) := by
  rw [sum_directions t]
  simp_rw [hold, hnew]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_directions d]
  rw [Finset.sum_add_distrib]
  ring

theorem momentum_sq (L : Length) (p : Fin 3 → ℤ) :
    (∑ c, momentum L p c ^ 2) = ‖momentum L p‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2 _ (momentum L p)).symm

theorem old_fiber_energy {n : ℕ} {L : Length} {a : ℝ} {k : ℕ} {p : Fin 3 → ℤ}
    (X : Configuration n L) (q : Direction n)
    (hnorm : Integrable (fun y => orbital n L a X y ^ 2) (singleLaw L))
    (hunit : (∫ y, orbital n L a X y ^ 2 ∂singleLaw L) = 1)
    (hd : MemLp (fun y => orbitalGradient n L a (q.1.succ, q.2) (insert X y))
      2 (singleLaw L))
    (hc : Integrable (fun y => (orbital n L a X y : ℂ) *
      orbitalGradient n L a (q.1.succ, q.2) (insert X y)) (singleLaw L))
    (hz : (∫ y, (orbital n L a X y : ℂ) *
      orbitalGradient n L a (q.1.succ, q.2) (insert X y) ∂singleLaw L) = 0)
    (hprod : ∀ᵐ y ∂singleLaw L,
      gradient (trialJet n L a k p) (q.1.succ, q.2) (insert X y) =
        ((orbital n L a X y : ℂ) * gradient (eigenJet n L a k) q X +
          scalar (eigenJet n L a k) X *
            orbitalGradient n L a (q.1.succ, q.2) (insert X y)) * character L p y) :
    (∫ y, ‖gradient (trialJet n L a k p) (q.1.succ, q.2) (insert X y)‖ ^ 2
      ∂singleLaw L) = ‖gradient (eigenJet n L a k) q X‖ ^ 2 +
        ‖scalar (eigenJet n L a k) X‖ ^ 2 *
          ∫ y, ‖orbitalGradient n L a (q.1.succ, q.2) (insert X y)‖ ^ 2 ∂singleLaw L := by
  rw [integral_congr_ae (hprod.mono fun _ hy => congrArg (fun z : ℂ => ‖z‖ ^ 2) hy)]
  exact (NIX027.old_coordinate_integral (singleLaw L) (orbital n L a X)
    (fun y => orbitalGradient n L a (q.1.succ, q.2) (insert X y)) (character L p)
    (scalar (eigenJet n L a k) X) (gradient (eigenJet n L a k) q X)
    hnorm hunit hd hc hz (NIX027.character_norm L p)).2

theorem new_fiber_energy {n : ℕ} {L : Length} {a : ℝ} {k : ℕ} {p : Fin 3 → ℤ}
    (X : Configuration n L) (c : Fin 3)
    (hnorm : Integrable (fun y => orbital n L a X y ^ 2) (singleLaw L))
    (hunit : (∫ y, orbital n L a X y ^ 2 ∂singleLaw L) = 1)
    (hd : MemLp (fun y => orbitalGradient n L a (0, c) (insert X y)) 2 (singleLaw L))
    (hr : ∀ᵐ y ∂singleLaw L, (orbitalGradient n L a (0, c) (insert X y)).im = 0)
    (hprod : ∀ᵐ y ∂singleLaw L,
      gradient (trialJet n L a k p) (0, c) (insert X y) =
        scalar (eigenJet n L a k) X *
          (orbitalGradient n L a (0, c) (insert X y) +
            Complex.I * (momentum L p c : ℂ) * (orbital n L a X y : ℂ)) * character L p y) :
    (∫ y, ‖gradient (trialJet n L a k p) (0, c) (insert X y)‖ ^ 2 ∂singleLaw L) =
      ‖scalar (eigenJet n L a k) X‖ ^ 2 *
        ((∫ y, ‖orbitalGradient n L a (0, c) (insert X y)‖ ^ 2 ∂singleLaw L) +
          momentum L p c ^ 2) := by
  rw [integral_congr_ae (hprod.mono fun _ hy => congrArg (fun z : ℂ => ‖z‖ ^ 2) hy)]
  have hφ : MemLp (fun y => (orbital n L a X y : ℂ)) 2 (singleLaw L) :=
    (NIX003.orbital_memLp n L a X).ofReal
  exact NIX027.new_coordinate_integral_of_real (singleLaw L) (orbital n L a X)
    (fun y => orbitalGradient n L a (0, c) (insert X y)) (character L p)
    (scalar (eigenJet n L a k) X) (momentum L p c) hnorm hunit hd
    (hφ.integrable_mul hd) (NIX027.character_norm L p) hr

theorem trial_fiber_energy
    (hnorm : OrbitalNormalizationStatement) (hderiv : NormalizedDerivativeStatement)
    (hprod : TrialProductRuleStatement)
    {n : ℕ} (hn : 0 < n) (L : Length) {a : ℝ} (ha : 0 < a)
    (he : exclusion n L a < 1) (hne : (torusAllowed n L a).Nonempty)
    (k : ℕ) (p : Fin 3 → ℤ)
    (hr : ∀ᵐ Z ∂torusLaw (n + 1) L, ∀ c : Fin 3,
      (orbitalGradient n L a (0, c) Z).im = 0) :
    ∀ᵐ X ∂torusLaw n L,
      (∑ q : Direction (n + 1), ∫ y,
        ‖gradient (trialJet n L a k p) q (insert X y)‖ ^ 2 ∂singleLaw L) =
      (∑ q : Direction n, ‖gradient (eigenJet n L a k) q X‖ ^ 2) +
        ‖scalar (eigenJet n L a k) X‖ ^ 2 *
          (orbitalEnergy n L a X + ‖momentum L p‖ ^ 2) := by
  let := NIX037.finite_single L
  let := NIX037.finite_torus n L
  have hpf := Measure.ae_ae_of_ae_prod
    ((NIX003.insert_measurePreserving n L).quasiMeasurePreserving.ae
      (hprod n hn L a ha he hne k p))
  have hrf := Measure.ae_ae_of_ae_prod
    ((NIX003.insert_measurePreserving n L).quasiMeasurePreserving.ae hr)
  filter_upwards [hderiv n L a ha he, hpf, hrf] with X hd hp hrX
  obtain ⟨hφ, hunit, _hbound⟩ := hnorm n L a ha he X
  rw [← momentum_sq]
  apply sum_direction_energy
  · intro q
    apply old_fiber_energy X q hφ hunit (hd.1 _).2 (hd.2.1 q).1 (hd.2.1 q).2
    filter_upwards [hp] with y hy
    have ht : tailConfiguration (Normal.insert X y) = X := rfl
    have hh : Normal.insert X y 0 = y := rfl
    simpa only [orbitalFunction, ht, hh] using hy.1 q
  · intro c
    apply new_fiber_energy X c hφ hunit (hd.1 _).2 (hrX.mono fun y hy => hy c)
    filter_upwards [hp] with y hy
    have ht : tailConfiguration (Normal.insert X y) = X := rfl
    have hh : Normal.insert X y 0 = y := rfl
    simpa only [orbitalFunction, ht, hh] using hy.2 c

end SFLean.Full.W.CC01.Energy
