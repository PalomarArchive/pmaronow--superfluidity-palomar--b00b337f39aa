module

public import SFLean.W.NIX026.WeakGradient
public import OAI.Analysis.HardSphere.Fourier.CharacterDerivativeFactor

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX026

open SFLean.Full.Operators SFLean.Full.Normal

theorem character_eq_prod (L : Length) (p : Fin 3 → ℤ) (y : Torus L) :
    character L p y = ∏ c : Fin 3, fourier (p c) (y c) := by
  have he (c : Fin 3) : fourier (p c) (y c) =
      Complex.exp (Complex.I * ((momentum L p c *
        (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (y c)).val : ℝ) : ℂ)) := by
    calc
      _ = fourier (p c)
          (((AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (y c)).val : ℝ) : AddCircle L.val) :=
        congrArg (fun z => fourier (p c) z) AddCircle.coe_equivIco.symm
      _ = _ := by
        rw [fourier_coe_apply]
        congr 1
        simp only [momentum, WithLp.ofLp_toLp, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_ofNat, Complex.ofReal_intCast]
        ring
  simp_rw [he]
  rw [← Complex.exp_sum]
  unfold character
  congr 1
  rw [Complex.ofReal_sum, Finset.mul_sum]

theorem character_eq_configurationCharacter (n : ℕ) (L : Length) (p : Fin 3 → ℤ) :
    (fun Z : Configuration (n + 1) L => character L p (Z 0)) =
      OAI.HardSphere.configurationCharacter (n + 1) L
        (fun q => if q.1 = 0 then p q.2 else 0) := by
  funext Z
  rw [character_eq_prod]
  simp [OAI.HardSphere.configurationCharacter, Fintype.prod_prod_type, Fin.prod_univ_succ]

theorem characterLift_smooth (n : ℕ) (L : Length) (p : Fin 3 → ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift (n + 1) => character L p (project (n + 1) L Y 0)) := by
  have h := OAI.HardSphere.configurationCharacter_smooth (n + 1) L
    (fun q => if q.1 = 0 then p q.2 else 0)
  change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun Y : Lift (n + 1) =>
      OAI.HardSphere.configurationCharacter (n + 1) L
        (fun q => if q.1 = 0 then p q.2 else 0) (project (n + 1) L Y)) at h
  simpa only [← character_eq_configurationCharacter] using h

theorem character_norm (L : Length) (p : Fin 3 → ℤ) (y : Torus L) :
    ‖character L p y‖ = 1 := by
  rw [character_eq_prod]
  simp only [norm_prod, fourier_apply, Circle.norm_coe, Finset.prod_const_one]

theorem torusDerivative_character (n : ℕ) (L : Length) (p : Fin 3 → ℤ)
    (q : Direction (n + 1)) (Z : Configuration (n + 1) L) :
    torusDerivative (n + 1) L (fun Z => character L p (Z 0)) q Z =
      (if q.1 = 0 then Complex.I * (momentum L p q.2 : ℂ) else 0) * character L p (Z 0) := by
  rw [character_eq_configurationCharacter]
  change OAI.HardSphere.coordDerivative (n + 1) L _ q Z = _
  rw [OAI.HardSphere.configurationCharacter_partial]
  rw [congrFun (character_eq_configurationCharacter n L p) Z]
  congr 1
  by_cases h : q.1 = 0
  · simp only [h, ite_true, OAI.HardSphere.characterDerivativeFactor, momentum,
      WithLp.ofLp_toLp, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_intCast]
    ring
  · simp [h, OAI.HardSphere.characterDerivativeFactor]

theorem weakGradient_mul_character {n : ℕ} {L : Length}
    {f : Configuration (n + 1) L → ℂ} {g : Direction (n + 1) → TorusL2 (n + 1) L}
    (hf : HasWeakGradient (n + 1) L f g) (p : Fin 3 → ℤ) :
    ∀ᵐ Z ∂torusLaw (n + 1) L, ∀ q,
      weakGradient (n + 1) L (fun Z => f Z * character L p (Z 0)) q Z =
        (g q Z + (if q.1 = 0 then Complex.I * (momentum L p q.2 : ℂ) else 0) * f Z) *
          character L p (Z 0) := by
  filter_upwards [weakGradient_mul_smooth (ψ := fun Z => character L p (Z 0))
    hf (characterLift_smooth n L p)] with Z hZ
  intro q
  rw [hZ q, torusDerivative_character]
  ring

theorem trial_phase_product_rule {n : ℕ} {L : Length} {a : ℝ} {k : ℕ}
    {g : Direction (n + 1) → TorusL2 (n + 1) L}
    (hf : HasWeakGradient (n + 1) L
      (fun Z => scalar (eigenJet n L a k) (tailConfiguration Z) * orbitalFunction n L a Z) g)
    (p : Fin 3 → ℤ) :
    ∀ᵐ Z ∂torusLaw (n + 1) L,
      (∀ q : Direction n,
        gradient (trialJet n L a k p) (q.1.succ, q.2) Z =
          g (q.1.succ, q.2) Z * character L p (Z 0)) ∧
      ∀ c : Fin 3,
        gradient (trialJet n L a k p) (0, c) Z =
          (g (0, c) Z + Complex.I * (momentum L p c : ℂ) *
            (scalar (eigenJet n L a k) (tailConfiguration Z) * orbitalFunction n L a Z)) *
              character L p (Z 0) := by
  filter_upwards [weakGradient_mul_character hf p] with Z hZ
  constructor
  · intro q
    change weakGradient (n + 1) L (trialFunction n L a k p) (q.1.succ, q.2) Z = _
    unfold trialFunction
    simpa only [Fin.succ_ne_zero, ite_false, zero_mul, add_zero] using hZ (q.1.succ, q.2)
  · intro c
    change weakGradient (n + 1) L (trialFunction n L a k p) (0, c) Z = _
    unfold trialFunction
    simpa only [ite_true] using hZ (0, c)

theorem trial_product_rule_of_unphased {n : ℕ} {L : Length} {a : ℝ} {k : ℕ}
    {g : Direction (n + 1) → TorusL2 (n + 1) L}
    (hf : HasWeakGradient (n + 1) L
      (fun Z => scalar (eigenJet n L a k) (tailConfiguration Z) * orbitalFunction n L a Z) g)
    (hold : ∀ᵐ Z ∂torusLaw (n + 1) L, ∀ q : Direction n,
      g (q.1.succ, q.2) Z =
        orbitalFunction n L a Z * gradient (eigenJet n L a k) q (tailConfiguration Z) +
          scalar (eigenJet n L a k) (tailConfiguration Z) * orbitalGradient n L a (q.1.succ, q.2) Z)
    (hnew : ∀ᵐ Z ∂torusLaw (n + 1) L, ∀ c : Fin 3,
      g (0, c) Z = scalar (eigenJet n L a k) (tailConfiguration Z) * orbitalGradient n L a (0, c) Z)
    (p : Fin 3 → ℤ) :
    ∀ᵐ Z ∂torusLaw (n + 1) L,
      (∀ q : Direction n,
        gradient (trialJet n L a k p) (q.1.succ, q.2) Z =
          (orbitalFunction n L a Z * gradient (eigenJet n L a k) q (tailConfiguration Z) +
            scalar (eigenJet n L a k) (tailConfiguration Z) *
              orbitalGradient n L a (q.1.succ, q.2) Z) * character L p (Z 0)) ∧
      ∀ c : Fin 3,
        gradient (trialJet n L a k p) (0, c) Z =
          scalar (eigenJet n L a k) (tailConfiguration Z) *
            (orbitalGradient n L a (0, c) Z +
              Complex.I * (momentum L p c : ℂ) * orbitalFunction n L a Z) * character L p (Z 0) := by
  filter_upwards [trial_phase_product_rule hf p, hold, hnew] with Z hphase ho hn
  constructor
  · intro q
    rw [hphase.1 q, ho q]
  · intro c
    rw [hphase.2 c, hn c]
    ring

end SFLean.Full.W.NIX026
