module

public import SFLean.W.CC01.Mult.Insertion
public import SFLean.W.CC01.Mult.OrbitalRegularity
public import SFLean.W.NIX026.FourierMultiplier

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.CC01.Mult
open SFLean.Full.Operators SFLean.Full.Normal

theorem zero_mem_form (n : ℕ) (L : Length) (a : ℝ) :
    (0 : TorusJet n L) ∈ torusFormDomain n L a := by
  apply subset_closure
  have hd (p : Direction n) :
      torusDerivative n L (0 : Configuration n L → ℂ) p = 0 := by
    funext Z
    simp [torusDerivative]
  have hg (p : Direction n) : MemLp (torusDerivative n L (0 : Configuration n L → ℂ) p)
      2 (torusLaw n L) := by rw [hd]; exact MemLp.zero
  refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_, MemLp.zero, hg, ?_⟩
  · simp
  · intro σ X
    rfl
  · apply PiLp.ext
    intro p
    cases p with
    | none => simp [makeJet, MemLp.toLp_zero]
    | some q => simp [makeJet, hd, MemLp.toLp_zero]

theorem eigenJet_mem_form (n : ℕ) (L : Length) (a : ℝ) (k : ℕ) :
    eigenJet n L a k ∈ torusFormDomain n L a := by
  classical
  unfold eigenJet spectralJets
  split_ifs with h
  · exact (Classical.choose_spec h).2.1 k
  · exact zero_mem_form n L a

theorem selected_derivative_ae {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∀ᵐ Z ∂torusLaw n L, ∀ q,
      weakGradient n L f q Z = torusDerivative n L f q Z := by
  have hl : LipschitzWith K (fun Y => f (project n L Y)) := by
    simpa only [mul_one, Function.comp_def] using hf.comp (NIX039.project_lipschitz n L)
  rw [NIX024.weakGradient_eq (NIX039.hasWeakGradient_classical hl)]
  exact Filter.eventually_all.mpr fun q => (NIX039.torusDerivative_memLp hl q).coeFn_toLp

theorem trial_product_rule_of_lipschitz {n : ℕ} {L : Length} {a : ℝ}
    {K : ℝ≥0} (hΦ : LipschitzWith K (orbitalFunction n L a)) (k : ℕ) (p : Fin 3 → ℤ) :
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
  let u := eigenJet n L a k
  let g := gradient (lipschitzInsertion (orbitalFunction n L a) hΦ u)
  have hw := insertion_weak hΦ (eigenJet_mem_form n L a k)
  have hd := selected_derivative_ae hΦ
  have hold : ∀ᵐ Z ∂torusLaw (n + 1) L, ∀ q : Direction n,
      g (q.1.succ, q.2) Z =
        orbitalFunction n L a Z * gradient u q (tailConfiguration Z) +
          scalar u (tailConfiguration Z) * orbitalGradient n L a (q.1.succ, q.2) Z := by
    filter_upwards [Filter.eventually_all.mpr
      (fun q : Direction n => insertion_gradient_succ_ae hΦ u q.1 q.2), hd] with Z hZ hdZ
    intro q
    change gradient (lipschitzInsertion (orbitalFunction n L a) hΦ u) _ Z = _
    rw [hZ q]
    change _ = _ + _ * weakGradient (n + 1) L (orbitalFunction n L a) _ Z
    rw [hdZ]
    ring
  have hnew : ∀ᵐ Z ∂torusLaw (n + 1) L, ∀ c : Fin 3,
      g (0, c) Z = scalar u (tailConfiguration Z) * orbitalGradient n L a (0, c) Z := by
    filter_upwards [Filter.eventually_all.mpr (insertion_gradient_zero_ae hΦ u), hd] with Z hZ hdZ
    intro c
    change gradient (lipschitzInsertion (orbitalFunction n L a) hΦ u) _ Z = _
    rw [hZ c]
    change _ = _ * weakGradient (n + 1) L (orbitalFunction n L a) _ Z
    rw [hdZ]
  exact NIX026.trial_product_rule_of_unphased hw hold hnew p

end SFLean.Full.W.CC01.Mult

namespace SFLean.Full.W.CC01

theorem TrialProductRuleStatement_holds : SFLean.Full.Normal.TrialProductRuleStatement := by
  intro n _hn L a ha he _hne k p
  obtain ⟨K, hK⟩ := Mult.orbital_function_lipschitz n L ha he
  exact Mult.trial_product_rule_of_lipschitz hK k p

end SFLean.Full.W.CC01
