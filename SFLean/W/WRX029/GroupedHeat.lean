module

public import SFLean.W.WRX029.BlockSpectrum
public import SFLean.Full.Operators.Fix.Reuse.OPW042.FormBounds
public import SFLean.Full.Operators.Easy
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Order.Ring.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SFLean.Full.W.WRX029
open SFLean.Full.Response SFLean.Full.Operators

theorem GroupedWeightedHeatStatement_holds :
    SFLean.Full.Response.GroupedWeightedHeatStatement := by
  intro hheat N hN L a ha hne B hB m t ht
  obtain ⟨e, he⟩ := block_minmax_enumeration B hB
  have hf : finiteLevels scalar (torusFormDomain N L a) kinetic := by
    intro n
    rw [he n]
    simp
  have hw (p : ℕ) :
      weightedHeatSum scalar (torusFormDomain N L a) kinetic p t ≠ ⊤ := by
    simpa only [twisted_zero] using (hheat N hN L a ha hne 0 t ht).2.2 p
  have hs (p : ℕ) : Summable (fun n => B.energy (e n).1 ^ p *
      Real.exp (-t * B.energy (e n).1)) := by
    have h := Fix.Reuse.OPW042.weighted_summable
      (torusFormDomain N L a) kinetic hf p t (hw p)
    convert h using 1
    funext n
    rw [he n, EReal.toReal_coe, abs_of_nonneg (hB.2.1 _).1]
  have hmajor : Summable (fun n => (2 : ℝ) ^ (m - 1) *
      ((1 + B.energy (e n).1 ^ m) * Real.exp (-t * B.energy (e n).1))) := by
    convert ((hs 0).add (hs m)).mul_left ((2 : ℝ) ^ (m - 1)) using 1
    funext n
    simp only [pow_zero, one_mul]
    ring
  have hflat : Summable (fun n => (1 + B.energy (e n).1) ^ m *
      Real.exp (-t * B.energy (e n).1)) := by
    apply hmajor.of_nonneg_of_le
    · intro n
      exact mul_nonneg (pow_nonneg (by linarith [(hB.2.1 (e n).1).1]) _) (Real.exp_nonneg _)
    · intro n
      have h := mul_le_mul_of_nonneg_right
        (add_pow_le (show (0 : ℝ) ≤ 1 by norm_num) (hB.2.1 (e n).1).1 m)
        (Real.exp_nonneg (-t * B.energy (e n).1))
      simpa only [one_pow, mul_assoc] using h
  have hsigma : Summable (fun i : Σ k, Fin (B.size k) =>
      (1 + B.energy i.1) ^ m * Real.exp (-t * B.energy i.1)) :=
    e.summable_iff.mp hflat
  have hgroup := (summable_sigma_of_nonneg (fun i : Σ k, Fin (B.size k) =>
    show 0 ≤ (1 + B.energy i.1) ^ m * Real.exp (-t * B.energy i.1) from
      mul_nonneg (pow_nonneg (by linarith [(hB.2.1 i.1).1]) _) (Real.exp_nonneg _))).mp hsigma
  simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc] using hgroup.2

end SFLean.Full.W.WRX029
