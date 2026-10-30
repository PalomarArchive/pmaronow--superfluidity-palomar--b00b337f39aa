module

public import SFLean.Full.Operators.Easy
public import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.Operators.Fix.Reuse.OPW041

open SFLean.Full.Operators

/-- Evaluation on an orthonormal vector selects its term in a summable rank-one series. -/
theorem orthonormal_rankOne_series_apply {H κ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : κ → H) (w : κ → ℂ) (hv : Orthonormal ℂ v)
    (hs : Summable (fun i => w i • InnerProductSpace.rankOne ℂ (v i) (v i)))
    (k : κ) :
    (∑' i, w i • InnerProductSpace.rankOne ℂ (v i) (v i)) (v k) = w k • v k := by
  classical
  rw [tsum_apply hs]
  simp [orthonormal_iff_ite.mp hv]

/-- The selected weak eigenvectors have the prescribed heat eigenvalues. -/
theorem HeatSpectralActionStatement_holds {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι] :
    SFLean.Full.Operators.HeatSpectralActionStatement (H := H) (ι := ι) := by
  intro hsum D q b hfamily t ht hfinite k
  exact orthonormal_rankOne_series_apply
    (fun j => scalar (spectralJets D q b j))
    (fun j => (Real.exp (-t * (minmax scalar D q j).toReal) : ℂ))
    (spectralJets_spec D q b hfamily).2.2.1
    (hsum D q b hfamily t ht hfinite) k

end SFLean.Full.Operators.Fix.Reuse.OPW041
