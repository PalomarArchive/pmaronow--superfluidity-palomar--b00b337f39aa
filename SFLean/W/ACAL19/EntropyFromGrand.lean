module

public import SFLean.Full.Contrib.ACAL19.HeatCompression
public import SFLean.W.ACAL19.ScalarEntropy
public import SFLean.W.THW062.EntropyBasics
public import SFLean.W.THW024.StateEntropy

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace SFLean.Full.W.ACAL19
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.ACAL19

/-- The zero-particle state has one positive spectral weight. -/
theorem vacuum_finite_entropy {g : Geometry} {r : ℝ} {O : Set Point}
    {σ : State g 0} (hσ : stateValid r O σ) : finiteEntropy σ ∧ entropy σ = 0 := by
  obtain ⟨k, hk, hz⟩ := THW024.vacuum_weights hσ
  apply THW062.entropy_eq_zero_of_zero_one_weights σ
  intro l
  by_cases hl : l = k
  · exact Or.inr (by simpa only [hl] using hk)
  · exact Or.inl (hz l hl)

/-- No initial finiteness of entropy is used in passing from a Bose heat bound
to the kinetic entropy estimate. -/
theorem kineticEntropy_of_heatCompression
    (hcomp : BosonicHeatCompressionStatement) {a C : ℝ}
    (hgrand : IdealGrandTraceStatement a C) : KineticEntropyStatement a C := by
  classical
  intro ha g hg r j O σ hO hsize hσ hK T hT
  obtain ⟨hheat, hgrandSum, hgrandBound⟩ := hgrand ha g hg O hO hsize T hT
  have hgrandT := mul_le_mul_of_nonneg_left hgrandBound hT.le
  by_cases hj : j = 0
  · subst j
    obtain ⟨hS, he⟩ := vacuum_finite_entropy hσ
    have hk : stateKinetic σ = 0 := by simp [stateKinetic, kinetic]
    have hG : 0 ≤ ∑' m, idealGrandTerm g O a T m := by
      apply tsum_nonneg
      intro m
      unfold idealGrandTerm
      positivity
    refine ⟨hS, ?_⟩
    rw [hk, he, Nat.cast_zero]
    nlinarith only [hgrandT, mul_nonneg hT.le hG]
  have hspec := THW062.spectralStateValid_of_stateValid hσ
  let I : Set ℕ := {k | 0 < σ.weight k}
  let p : I → ℝ := fun i => σ.weight i.val
  let E : I → ℝ := fun i => a * kinetic (σ.vector i.val)
  have hI : I.Nonempty := THW024.state_has_positive_weight hσ
  have : Nonempty I := hI.to_subtype
  have hp1 : HasSum p 1 := THW062.positive_weights_hasSum hspec
  have hkin : HasSum (fun i : I => σ.weight i.val * kinetic (σ.vector i.val))
      (stateKinetic σ) := by
    apply (hasSum_subtype_iff_of_support_subset (s := I) ?_).mpr hK.hasSum
    intro k hk
    have hw : σ.weight k ≠ 0 := (mul_ne_zero_iff.mp hk).1
    exact lt_of_le_of_ne (hσ.1 k) (Ne.symm hw)
  have hE : HasSum (fun i => p i * E i) (a * stateKinetic σ) := by
    convert hkin.mul_left a using 1
    funext i
    dsimp only [p, E]
    ring
  have hfinite (s : Finset I) :
      (∑ i ∈ s, Real.exp (-E i / T)) ≤
        Real.exp ((j : ℝ) + ∑' m, idealGrandTerm g O a T m) := by
    have hb := hcomp a ha g hg r j (Nat.pos_of_ne_zero hj) O hO hsize T hT hheat hgrandSum
      I (fun i => σ.vector i.val) (fun i => (hσ.2.2.1 i.val i.property).1)
      (THW062.positive_spectral_vectors_orthonormal hspec) s
    simpa only [E, neg_mul] using hb
  have hh : Summable (fun i : I => Real.exp (-E i / T)) :=
    summable_of_sum_le (fun _ => Real.exp_nonneg _) hfinite
  have hbudget : (∑' i : I, Real.exp (-E i / T)) ≤
      Real.exp ((j : ℝ) + ∑' m, idealGrandTerm g O a T m) :=
    Real.tsum_le_of_sum_le (fun _ => Real.exp_nonneg _) hfinite
  obtain ⟨hterms, hb⟩ := entropy_control_of_heat_budget (p := p) (E := E) hT
    (fun i => hσ.1 i.val) hp1 hE.summable hh hbudget
  have hsupport : Function.support (fun k => Real.negMulLog (σ.weight k)) ⊆ I := by
    intro k hk
    have hw : σ.weight k ≠ 0 := by
      intro hz
      exact hk (by simp [hz])
    exact lt_of_le_of_ne (hσ.1 k) (Ne.symm hw)
  have htermsAll : Summable (fun k => Real.negMulLog (σ.weight k)) :=
    ((hasSum_subtype_iff_of_support_subset hsupport).mp hterms.hasSum).summable
  have hS : finiteEntropy σ :=
    (THW062.finiteEntropy_iff_summable_entropy_terms hspec).mpr htermsAll
  have hentropy : HasSum (fun i : I => Real.negMulLog (p i)) (entropy σ) :=
    THW062.positive_entropy_hasSum hspec hS
  rw [hentropy.tsum_eq, hE.tsum_eq] at hb
  refine ⟨hS, ?_⟩
  nlinarith only [hb, hgrandT]

/-- The exact ACAL leaf follows once the finite Bose heat compression is proved. -/
theorem EntropyFromGrandStatement_of_heatCompression
    (hcomp : BosonicHeatCompressionStatement) :
    SFLean.Full.Contrib.ACAL.EntropyFromGrandStatement := by
  intro hgrand a ha
  obtain ⟨C, hC, hgrandC⟩ := hgrand a ha
  exact ⟨C, hC, kineticEntropy_of_heatCompression hcomp hgrandC⟩

end SFLean.Full.W.ACAL19
