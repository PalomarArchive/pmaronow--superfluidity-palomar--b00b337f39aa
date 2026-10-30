module

public import SFLean.Full.Operators.Easy
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section

open scoped Topology BigOperators

namespace SFLean.Full.Operators.Fix.Reuse.OPW024

open SFLean.Full.Operators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

omit [CompleteSpace H] in
theorem heatWeights_hasSum (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (hlevels : finiteLevels scalar D q) (t : ℝ) (hfinite : heatSum scalar D q t ≠ ⊤) :
    HasSum (fun k : ℕ => Real.exp (-t * (minmax scalar D q k).toReal))
      (heatSum scalar D q t).toReal := by
  have hterm (k : ℕ) :
      (heatWeight t (minmax scalar D q k)).toReal =
        Real.exp (-t * (minmax scalar D q k).toReal) := by
    simp [heatWeight, (hlevels k).1, (hlevels k).2, Real.exp_nonneg]
  have hsum := ENNReal.hasSum_toReal hfinite
  rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfinite)] at hsum
  simpa only [heatSum, hterm] using hsum

omit [CompleteSpace H] in
theorem rankOne_diagonal (x v : H) (w : ℝ) :
    (inner ℂ x (((w : ℂ) • InnerProductSpace.rankOne ℂ v v) x)).re =
      w * ‖inner ℂ x v‖ ^ 2 := by
  simp only [smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right]
  rw [← inner_conj_symm v x, RCLike.conj_mul]
  simp [← Complex.ofReal_pow]

/-- Parseval and the exchange of summable nonnegative series give the diagonal trace. -/
theorem rankOneTrace_hasSum (K : Submodule ℂ H) {I : Type*}
    (e : HilbertBasis I ℂ K) (u : ℕ → K) (hu : ∀ k, ‖u k‖ = 1)
    (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw : Summable w) :
    HasSum (fun i => (inner ℂ (e i : H)
      ((∑' k : ℕ, (w k : ℂ) •
        InnerProductSpace.rankOne ℂ (u k : H) (u k : H)) (e i : H))).re)
      (∑' k, w k) := by
  let A := fun k : ℕ => (w k : ℂ) •
    InnerProductSpace.rankOne ℂ (u k : H) (u k : H)
  have hA : Summable A := by
    apply Summable.of_norm
    simpa [A, norm_smul, InnerProductSpace.norm_rankOne, Submodule.norm_coe, hu,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 _)] using hw
  let d := fun k i => w k * ‖inner ℂ (e i) (u k)‖ ^ 2
  have hrow (k : ℕ) : HasSum (d k) (w k) := by
    have hp : HasSum (fun i => ‖inner ℂ (e i) (u k)‖ ^ 2) 1 := by
      simpa [HilbertBasis.repr_apply_apply, hu] using
        lp.hasSum_norm (p := 2) (by norm_num) (e.repr (u k))
    simpa only [d, mul_one] using hp.mul_left (w k)
  have hprod : Summable (Function.uncurry d) := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (hw0 p.1) (sq_nonneg _))).mpr
    exact ⟨fun k => (hrow k).summable, hw.congr (fun k => (hrow k).tsum_eq.symm)⟩
  have hdiag (i : I) : HasSum (fun k => d k i)
      (inner ℂ (e i : H) ((∑' k, A k) (e i : H))).re := by
    have hs := Complex.hasSum_re
      ((hA.hasSum.mapL (ContinuousLinearMap.apply ℂ H (e i : H))).mapL
        (innerSL ℂ (e i : H)))
    simpa only [ContinuousLinearMap.apply_apply, innerSL_apply_apply, A,
      rankOne_diagonal, d, Submodule.coe_inner] using hs
  have htotal : (∑' i, ∑' k, d k i) = ∑' k, w k := by
    rw [hprod.tsum_comm]
    exact tsum_congr (fun k => (hrow k).tsum_eq)
  have hs : HasSum (fun i => ∑' k, d k i) (∑' i, ∑' k, d k i) :=
    hprod.prod_symm.prod.hasSum
  rw [htotal] at hs
  exact hs.congr_fun (fun i => (hdiag i).tsum_eq.symm)

theorem heatTraceBasis_holds : HeatTraceBasisStatement (H := H) (ι := ι) := by
  intro D q b hex t _ht hfinite I e
  have hspec := spectralJets_spec D q b hex
  let u : ℕ → physicalSpace D := fun k =>
    ⟨scalar (spectralJets D q b k),
      (Submodule.le_topologicalClosure _) (Submodule.subset_span
        ⟨spectralJets D q b k, hspec.2.1 k, rfl⟩)⟩
  have hu (k : ℕ) : ‖u k‖ = 1 := hspec.2.2.1.norm_eq_one k
  have hw := heatWeights_hasSum D q hspec.1 t hfinite
  have htrace := rankOneTrace_hasSum (physicalSpace D) e u hu
    (fun k => Real.exp (-t * (minmax scalar D q k).toReal))
    (fun _ => (Real.exp_pos _).le) hw.summable
  rw [hw.tsum_eq] at htrace
  exact htrace

theorem GibbsBasisIndependenceStatement_holds :
    GibbsBasisIndependenceStatement (H := H) (ι := ι) := by
  intro D q b T hex hpos hfinite I e
  have hz0 : partition scalar D q T ≠ 0 := ne_of_gt hpos
  have hzreal : (partition scalar D q T).toReal ≠ 0 :=
    ne_of_gt (ENNReal.toReal_pos hz0 hfinite)
  have htrace := heatTraceBasis_holds D q b hex T.val⁻¹
    (inv_pos.mpr T.property) hfinite I e
  have hnormalized := htrace.mul_left (partition scalar D q T).toReal⁻¹
  rw [← partition, inv_mul_cancel₀ hzreal] at hnormalized
  apply hnormalized.congr_fun
  intro i
  simp [gibbsDensity, hz0, hfinite, inner_smul_right, Complex.mul_re]

end SFLean.Full.Operators.Fix.Reuse.OPW024
