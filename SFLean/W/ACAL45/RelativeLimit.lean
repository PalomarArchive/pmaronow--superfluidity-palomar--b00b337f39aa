module

public import SFLean.W.BHYP.DPI

@[expose] public section

noncomputable section
open Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.ACAL45
open SFLean.Full.Entropy

theorem eventually_le_add_of_ofReal_le_liminf (x : ℝ) (y : ℕ → ℝ)
    (hy : ∀ n, 0 ≤ y n)
    (h : ENNReal.ofReal x ≤ liminf (fun n => ENNReal.ofReal (y n)) atTop)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, x ≤ y n + ε := by
  by_cases hx : x ≤ ε
  · exact Eventually.of_forall (fun n => by linarith [hy n])
  · have hp : 0 < x - ε := by linarith
    have ht : ENNReal.ofReal (x - ε) < ENNReal.ofReal x := by
      exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by linarith, by linarith⟩
    have he := eventually_lt_of_lt_liminf (ht.trans_le h)
    filter_upwards [he] with n hn
    have hc : x - ε < y n := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp.le).mp hn
    linarith

theorem relative_value_eventually_le_add
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (a : HilbertBasis ℕ ℂ E) (r : ℕ → RelativePair E) (s : RelativePair E)
    (hr : ∀ n, (r n).Valid a) (hs : s.Valid a) (hc : RelativePair.Converges a r s)
    (x : ℝ) (y : ℕ → ℝ) (hy : ∀ n, 0 ≤ y n)
    (hx : s.value = ENNReal.ofReal x) (hyr : ∀ n, (r n).value = ENNReal.ofReal (y n))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, x ≤ y n + ε := by
  have h := BHYP.RelativeEntropyLowerSemicontinuityStatement_holds E a r s hr hs hc
  rw [hx] at h
  simp only [hyr] at h
  exact eventually_le_add_of_ofReal_le_liminf x y hy h ε hε

end SFLean.Full.W.ACAL45
