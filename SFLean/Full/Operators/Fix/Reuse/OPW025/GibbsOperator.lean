module

public import SFLean.Full.Operators.GibbsNodes
public import SFLean.Full.Operators.Easy
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Operators.Fix.Reuse.OPW025

open SFLean.Full.Operators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

theorem spectralWeight_hasSum (D : Set (FormJet H ι)) q T
    (hfinite : finiteLevels scalar D q) (hZ : partition scalar D q T ≠ ⊤) :
    HasSum (spectralWeight D q T) (partition scalar D q T).toReal := by
  have hw (k : ℕ) :
      (heatWeight T.val⁻¹ (minmax scalar D q k)).toReal = spectralWeight D q T k := by
    simp only [heatWeight, ite_eq_right (hfinite k).2, ite_eq_right (hfinite k).1,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), spectralWeight]
    congr 1
    rw [div_eq_mul_inv]
    ring
  have hs := ENNReal.hasSum_toReal hZ
  rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hZ)] at hs
  simpa only [partition, heatSum, hw] using hs

omit [Fintype ι] in
theorem diagonal_norm_le (B : H →L[ℂ] H) (v : H) (hv : ‖v‖ = 1) :
    ‖inner ℂ v (B v)‖ ≤ ‖B‖ := by
  calc
    ‖inner ℂ v (B v)‖ ≤ ‖v‖ * ‖B v‖ := norm_inner_le_norm v (B v)
    _ ≤ ‖v‖ * (‖B‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm v) (norm_nonneg v)
    _ = ‖B‖ := by rw [hv, mul_one, one_mul]

theorem GibbsOperatorSummabilityStatement_holds :
    SFLean.Full.Operators.GibbsOperatorSummabilityStatement (H := H) (ι := ι) := by
  intro D q b T hex hZpos hZfinite B
  have hspec := spectralJets_spec D q b hex
  have hw := spectralWeight_hasSum D q T hspec.1 hZfinite
  have hmajor (k : ℕ) :
      ‖(spectralWeight D q T k : ℂ) *
        inner ℂ (scalar (spectralJets D q b k)) (B (scalar (spectralJets D q b k)))‖ ≤
      spectralWeight D q T k * ‖B‖ := by
    have hwpos : 0 < spectralWeight D q T k := Real.exp_pos _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwpos]
    exact mul_le_mul_of_nonneg_left
      (diagonal_norm_le B _ (hspec.2.2.1.norm_eq_one k)) (le_of_lt hwpos)
  have hterms := (hw.summable.mul_right ‖B‖).of_norm_bounded hmajor
  refine ⟨hterms, ?_⟩
  have hZreal : 0 < (partition scalar D q T).toReal :=
    ENNReal.toReal_pos (ne_of_gt hZpos) hZfinite
  have hnorm := tsum_of_norm_bounded (hw.mul_right ‖B‖) hmajor
  have hguard : partition scalar D q T ≠ 0 ∧ partition scalar D q T ≠ ⊤ ∧
      Summable (fun k => (spectralWeight D q T k : ℂ) *
        inner ℂ (scalar (spectralJets D q b k)) (B (scalar (spectralJets D q b k)))) :=
    ⟨ne_of_gt hZpos, hZfinite, hterms⟩
  dsimp only [gibbsOperatorExpectation]
  rw [ite_eq_left hguard, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZreal]
  exact (div_le_iff₀ hZreal).2 (by simpa only [mul_comm] using hnorm)

end SFLean.Full.Operators.Fix.Reuse.OPW025
