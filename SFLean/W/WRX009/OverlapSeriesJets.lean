module

public import SFLean.W.WRX009.CharacterSeries

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators ENNReal

namespace SFLean.Full.W.WRX009
open SFLean.Full.Response SFLean.Full.Operators SFLean.Full.Defs

theorem axialMomentum {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (k : ℕ) (s : ℝ) :
    blockMomentum B k (axialTwist s) = (s : ℂ) • B.momentum k 0 := by
  simp [blockMomentum, axialTwist]

theorem overlapCharacter {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hH : HermitianMomenta B) (T : Temperature)
    (k : ℕ) (s : ℝ) :
    overlapTraceTerm B (inverseTemperature T)
        (axialTwist (2 * T.val⁻¹ * s / L.val)) k =
      characterJet (B.size k) (hH.1 k 0).eigenvalues
        (2 * T.val⁻¹ / L.val) (Real.exp (-T.val⁻¹ * B.energy k)) 0 s := by
  rw [overlapTraceTerm, axialMomentum, smul_smul, trace_exp_hermitian (hH.1 k 0)]
  simp only [characterJet, pow_zero, one_mul, inverseTemperature]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  push_cast
  ring

theorem overlapAxis_zero {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (T : Temperature) :
    overlapAxis B T 0 = blockPartition B (inverseTemperature T) 0 := by
  simp [overlapAxis, overlapTraceTerm, blockPartition, blockTraceTerm,
    blockMomentum, axialTwist]

theorem real_trace_pow {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.IsHermitian) (j : ℕ) :
    Matrix.trace (P ^ j) = ((Matrix.trace (P ^ j)).re : ℂ) := by
  rw [trace_pow_hermitian hP j]
  simp [← Complex.ofReal_pow, ← Complex.ofReal_sum]

theorem momentum_character_sum {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hH : HermitianMomenta B) (T : Temperature) (j : ℕ) :
    (∑' k, characterJet (B.size k) (hH.1 k 0).eigenvalues
      (2 * T.val⁻¹ / L.val) (Real.exp (-T.val⁻¹ * B.energy k)) j 0) =
      (Complex.I * (2 * T.val⁻¹ / L.val : ℝ)) ^ j *
        ((∑' k, momentumTerm B (inverseTemperature T) j k : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [characterJet_zero, ← trace_pow_hermitian (hH.1 k 0) j,
    real_trace_pow (hH.1 k 0) j]
  simp only [momentumTerm, inverseTemperature, Complex.ofReal_mul]
  ring

theorem OverlapSeriesJetsStatement_holds :
    SFLean.Full.Response.OverlapSeriesJetsStatement := by
  intro _ _ hheat N hN L a T ha hne B _ hH _ hZ hsum
  let d := B.size
  let p := fun k => (hH.1 k 0).eigenvalues
  let c := 2 * T.val⁻¹ / L.val
  let w := fun k => Real.exp (-T.val⁻¹ * B.energy k)
  have hw : ∀ k, 0 ≤ w k := fun k => (Real.exp_pos _).le
  have hs0 : Summable (fun k => w k * (d k : ℝ)) := by
    convert hsum 0 (by norm_num) using 1
    funext k
    simp [momentumTerm, w, d, inverseTemperature]
  have hs2 : Summable (fun k => w k * ∑ i, (p k i) ^ 2) := by
    convert hsum 2 (by norm_num) using 1
    funext k
    rw [momentumTerm, trace_pow_hermitian (hH.1 k 0) 2]
    simp [w, p, inverseTemperature, ← Complex.ofReal_pow, ← Complex.ofReal_sum]
  have hM := characterMajorant_summable d p c w hs0 hs2
  obtain ⟨hc, hd1, hd2⟩ := characterSeries_jets d p c w hw hM
  have heq : overlapAxis B T = (fun s => ∑' k, characterJet (d k) (p k) c (w k) 0 s) := by
    funext s
    unfold overlapAxis
    exact tsum_congr (fun k => overlapCharacter B hH T k s)
  have hpos : 0 < (torusPartition N L a T 0).toReal := by
    have hh := hheat N hN L a ha hne 0 T.val⁻¹ (inv_pos.mpr T.property)
    exact ENNReal.toReal_pos (ne_of_gt hh.1) hh.2.1
  have hmoment (j : ℕ) :
      (torusPartition N L a T 0).toReal * momentumMoment B T j =
        ∑' k, momentumTerm B (inverseTemperature T) j k := by
    unfold momentumMoment
    field_simp
  refine ⟨(overlapAxis_zero B T).trans hZ.symm, ?_, ?_, ?_⟩
  · rw [heq]
    exact hc
  · rw [heq]
    convert hd1 using 1
    dsimp [d, p, c, w]
    rw [momentum_character_sum B hH T 1, pow_one, ← hmoment 1]
    push_cast
    ring
  · rw [heq]
    convert hd2 using 1
    dsimp [d, p, c, w]
    rw [momentum_character_sum B hH T 2, ← hmoment 2]
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring

end SFLean.Full.W.WRX009
