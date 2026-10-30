module

public import SFLean.Full.Contrib.ACAL44.Residuals
public import SFLean.W.AFD26.CovarianceDomain
public import SFLean.W.THX002.StateEntropy
public import SFLean.W.THW021.ScalarInjectivity

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID
open SFLean.Full.Thermal.Energy

theorem CovarianceKineticStatement_holds :
    SFLean.Full.Contrib.ACAL44.CovarianceKineticStatement := by
  intro g hg r j v hv hform τ hτ hpair
  have hs := THX006.stateValid_spectral hτ
  have h₂ := (memLp_two_iff_integrable_sq_norm hv.fst.aestronglyMeasurable).mp hv.fst
  have he (n : ℕ) (hn : 0 < τ.weight n) :
      THX006.covariance (configLaw g j) (fun x => (v x).1) (τ.vector n).1 =
        (τ.weight n : ℂ) • (τ.vector n).1 := by
    apply ext_inner_left ℂ
    intro u
    rw [THX006.covariance_pair hv.fst.aestronglyMeasurable h₂,
      ← hpair u (τ.vector n).1, ← THX002.stateOperator_pair hs,
      THX002.stateOperator_eigenvector hs hn]
  have hr := AFD26.reconstructedState_valid hv hform hs he
  have hj (n : ℕ) (hn : 0 < τ.weight n) :
      (AFD26.reconstructedState (configLaw g j) v τ).vector n = τ.vector n := by
    exact THW021.ScalarInjectivityStatement_holds g hg r j univ true _ _
      (hr.2.2.1 n hn).1 (hτ.2.2.1 n hn).1 rfl
  apply (AFD26.reconstructedState_finiteKinetic hv hs he).congr
  intro n
  by_cases hn : 0 < τ.weight n
  · change τ.weight n * kinetic
        ((AFD26.reconstructedState (configLaw g j) v τ).vector n) = _
    rw [hj n hn]
  · have hz : τ.weight n = 0 := le_antisymm (le_of_not_gt hn) (hτ.1 n)
    change τ.weight n * _ = τ.weight n * _
    simp only [hz, zero_mul]

end SFLean.Full.W.RESID
