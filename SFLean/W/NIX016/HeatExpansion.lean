module

public import SFLean.Full.Normal.TraceNodes
public import SFLean.Full.Operators.Easy
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section
set_option autoImplicit false

open SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX016

section General

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

omit [CompleteSpace H] in
theorem heatWeights_summable (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (hlevels : finiteLevels scalar D q) (t : ℝ)
    (hfinite : heatSum scalar D q t ≠ ⊤) :
    Summable (fun k : ℕ => Real.exp (-t * (minmax scalar D q k).toReal)) := by
  have hterm (k : ℕ) :
      (heatWeight t (minmax scalar D q k)).toReal =
        Real.exp (-t * (minmax scalar D q k).toReal) := by
    simp [heatWeight, (hlevels k).1, (hlevels k).2, Real.exp_nonneg]
  simpa only [hterm] using
    (ENNReal.summable_toReal
      (f := fun k : ℕ => heatWeight t (minmax scalar D q k)) hfinite)

theorem heatRankOne_summable (D : Set (FormJet H ι)) q b
    (heigen : ∃ v, IsMinmaxEigenfamily D q b v) (t : ℝ)
    (hfinite : heatSum scalar D q t ≠ ⊤) :
    Summable (fun k : ℕ =>
      (Real.exp (-t * (minmax scalar D q k).toReal) : ℂ) •
        InnerProductSpace.rankOne ℂ (scalar (spectralJets D q b k))
          (scalar (spectralJets D q b k))) := by
  have hspec := spectralJets_spec D q b heigen
  apply (heatWeights_summable D q hspec.1 t hfinite).of_norm_bounded
  intro k
  have hunit := hspec.2.2.1.norm_eq_one k
  simp only [norm_smul, InnerProductSpace.norm_rankOne, hunit, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), le_refl]

omit [CompleteSpace H] [Fintype ι] in
theorem rankOne_diagonal (x v : H) (w : ℝ) :
    (inner ℂ x (((w : ℂ) • InnerProductSpace.rankOne ℂ v v) x)).re =
      w * ‖inner ℂ x v‖ ^ 2 := by
  simp only [smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right]
  rw [← inner_conj_symm v x, RCLike.conj_mul]
  simp [← Complex.ofReal_pow]

theorem heatDiagonal_hasSum (D : Set (FormJet H ι)) q b
    (heigen : ∃ v, IsMinmaxEigenfamily D q b v) (t : ℝ)
    (hfinite : heatSum scalar D q t ≠ ⊤) (x : H) :
    HasSum (fun k : ℕ => Real.exp (-t * (minmax scalar D q k).toReal) *
      ‖inner ℂ x (scalar (spectralJets D q b k))‖ ^ 2)
      (inner ℂ x (heatOperator D q b t x)).re := by
  have hs := Complex.hasSum_re
    (((heatRankOne_summable D q b heigen t hfinite).hasSum.mapL
      (ContinuousLinearMap.apply ℂ H x)).mapL (innerSL ℂ x))
  simpa only [ContinuousLinearMap.apply_apply, innerSL_apply_apply,
    rankOne_diagonal, heatOperator] using hs

theorem heatDiagonal_expansion (D : Set (FormJet H ι)) q b
    (heigen : ∃ v, IsMinmaxEigenfamily D q b v) (t : ℝ)
    (hfinite : heatSum scalar D q t ≠ ⊤) (x : H) :
    ENNReal.ofReal (inner ℂ x (heatOperator D q b t x)).re =
      ∑' k : ℕ, heatWeight t (minmax scalar D q k) *
        ENNReal.ofReal (‖inner ℂ x (scalar (spectralJets D q b k))‖ ^ 2) := by
  have hspec := spectralJets_spec D q b heigen
  have hs := heatDiagonal_hasSum D q b heigen t hfinite x
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) hs.summable]
  apply tsum_congr
  intro k
  simp only [heatWeight, ite_eq_right (hspec.1 k).1, ite_eq_right (hspec.1 k).2,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]

end General

theorem DistinguishedHeatExpansionStatement_holds :
    SFLean.Full.Normal.DistinguishedHeatExpansionStatement := by
  intro hspectrum n L a β ha hβ hne u
  obtain ⟨heigen, hheat⟩ := hspectrum n L a ha hne
  exact heatDiagonal_expansion (SFLean.Full.Normal.distinguishedDomain n L a)
    kinetic kineticPair heigen β (hheat β hβ).2 (u : TorusL2 (n + 1) L)

end SFLean.Full.W.NIX016
