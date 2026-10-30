module

public import SFLean.Full.Operators.Fix.Reuse.OPW024.GibbsBasis

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.OPX004

open SFLean.Full.Operators
open scoped Topology BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Summing into a complete subspace gives convergence in the ambient operator space. -/
theorem rankOne_summable_of_complete_subspace (K : Submodule ℂ H) [CompleteSpace K]
    (u : ℕ → K) (hu : ∀ k, ‖u k‖ = 1) (w : ℕ → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw : Summable w) :
    Summable (fun k : ℕ => (w k : ℂ) •
      InnerProductSpace.rankOne ℂ (u k : H) (u k : H)) := by
  have hB : Summable (fun k : ℕ => (w k : ℂ) •
      InnerProductSpace.rankOne ℂ (u k) (u k : H)) := by
    apply Summable.of_norm
    simpa [norm_smul, InnerProductSpace.norm_rankOne, Submodule.norm_coe, hu,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 _)] using hw
  have h := hB.mapL (ContinuousLinearMap.compL ℂ H K H K.subtypeL)
  apply h.congr
  intro k
  ext x
  simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    smul_apply, InnerProductSpace.rankOne_apply, Submodule.subtypeL_apply,
    Submodule.coe_smul_of_tower]

/-- Parseval computes the trace of a positive summable rank-one series. -/
theorem rankOneTrace_hasSum (K : Submodule ℂ H) {I : Type*}
    (e : HilbertBasis I ℂ K) (u : ℕ → K) (hu : ∀ k, ‖u k‖ = 1)
    (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw : Summable w) :
    HasSum (fun i => (inner ℂ (e i : H)
      ((∑' k : ℕ, (w k : ℂ) •
        InnerProductSpace.rankOne ℂ (u k : H) (u k : H)) (e i : H))).re)
      (∑' k, w k) := by
  let : CompleteSpace K := e.repr.toIsometryEquiv.completeSpace
  let A := fun k : ℕ => (w k : ℂ) •
    InnerProductSpace.rankOne ℂ (u k : H) (u k : H)
  have hA : Summable A := rankOne_summable_of_complete_subspace K u hu w hw0 hw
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
      SFLean.Full.Operators.Fix.Reuse.OPW024.rankOne_diagonal, d,
      Submodule.coe_inner] using hs
  have htotal : (∑' i, ∑' k, d k i) = ∑' k, w k := by
    rw [hprod.tsum_comm]
    exact tsum_congr (fun k => (hrow k).tsum_eq)
  have hs : HasSum (fun i => ∑' k, d k i) (∑' i, ∑' k, d k i) :=
    hprod.prod_symm.prod.hasSum
  rw [htotal] at hs
  exact hs.congr_fun (fun i => (hdiag i).tsum_eq.symm)

variable {ι : Type*} [Fintype ι]

/-- The frozen heat trace statement holds without additional premises. -/
theorem HeatTraceBasisStatement_holds :
    SFLean.Full.Operators.HeatTraceBasisStatement (H := H) (ι := ι) := by
  intro D q b hex t _ht hfinite I e
  have hspec := spectralJets_spec D q b hex
  let u : ℕ → physicalSpace D := fun k =>
    ⟨scalar (spectralJets D q b k),
      (Submodule.le_topologicalClosure _) (Submodule.subset_span
        ⟨spectralJets D q b k, hspec.2.1 k, rfl⟩)⟩
  have hu (k : ℕ) : ‖u k‖ = 1 := hspec.2.2.1.norm_eq_one k
  have hw := SFLean.Full.Operators.Fix.Reuse.OPW024.heatWeights_hasSum
    D q hspec.1 t hfinite
  have htrace := rankOneTrace_hasSum (physicalSpace D) e u hu
    (fun k => Real.exp (-t * (minmax scalar D q k).toReal))
    (fun _ => (Real.exp_pos _).le) hw.summable
  rw [hw.tsum_eq] at htrace
  exact htrace

end SFLean.Full.W.OPX004
