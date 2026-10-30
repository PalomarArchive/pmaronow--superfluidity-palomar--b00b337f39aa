module

public import SFLean.Full.Operators.Heat
public import SFLean.Full.Operators.Easy
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section
set_option autoImplicit false

open SFLean.Full.Operators
open scoped ENNReal

namespace SFLean.Full.Operators.Fix.Reuse.OPW040

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

omit [CompleteSpace H] in
theorem summable_exp_minmax_of_heatSum_ne_top
    (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ) (t : ℝ)
    (hfinite : finiteLevels scalar D q) (hheat : heatSum scalar D q t ≠ ⊤) :
    Summable (fun k : ℕ => Real.exp (-t * (minmax scalar D q k).toReal)) := by
  have hterm (k : ℕ) :
      (heatWeight t (minmax scalar D q k)).toReal =
        Real.exp (-t * (minmax scalar D q k).toReal) := by
    simp [heatWeight, (hfinite k).1, (hfinite k).2, Real.exp_nonneg]
  simpa only [hterm] using
    (ENNReal.summable_toReal (f := fun k : ℕ => heatWeight t (minmax scalar D q k)) hheat)

theorem HeatRankOneSummabilityStatement_holds :
    SFLean.Full.Operators.HeatRankOneSummabilityStatement (H := H) (ι := ι) := by
  intro D q b heigen t _ht hheat
  have hspec := spectralJets_spec D q b heigen
  apply (summable_exp_minmax_of_heatSum_ne_top D q t hspec.1 hheat).of_norm_bounded
  intro k
  have hunit := hspec.2.2.1.norm_eq_one k
  simp only [norm_smul, InnerProductSpace.norm_rankOne, hunit, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), le_refl]

end SFLean.Full.Operators.Fix.Reuse.OPW040
