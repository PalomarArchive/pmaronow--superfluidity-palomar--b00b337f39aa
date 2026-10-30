module

public import SFLean.W.ENW019.Rows
public import SFLean.W.ENW019.Scalar

@[expose] public section

namespace SFLean.Full.W.ENW019

noncomputable section
open scoped BigOperators ENNReal
open SFLean.Full.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem ResolventTestUpperStatement_holds (a : HilbertBasis ℕ ℂ E) :
    SFLean.Full.Entropy.ResolventTestUpperStatement a := by
  intro r hr t ht X hX
  let g (i j : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal (‖inner ℂ (r.secondBasis j) (r.firstBasis i)‖ ^ 2) *
      scalarResolvent (r.firstEigenvalue i) (r.secondEigenvalue j) t
  have hb (i : ℕ) : ENNReal.ofReal (testRow r X t i) ≤ ∑' j, g i j := by
    apply ofReal_hasSum_le (row_hasSum a r hr X t i)
    intro j
    exact scalar_test_upper _ _ _ (hr.2.2.1.1 i) (hr.2.2.2.1 j) ht
      (inner ℂ (r.firstBasis i) (X (r.secondBasis j)))
      (inner ℂ (r.secondBasis j) (r.firstBasis i))
  calc
    ENNReal.ofReal (finiteRankTest a r.first r.second X t) ≤ ∑' i, ∑' j, g i j :=
      ofReal_hasSum_le
        (rows_hasSum a r hr X (finiteExpansion_of_finiteDimensional X hX) t) _ hb
    _ = _ := ENNReal.tsum_prod.symm

end
end SFLean.Full.W.ENW019
