module

public import SFLean.W.RESID323.OneParticle
public import SFLean.W.RESID323.Energy
public import SFLean.W.RESID323.Total
public import SFLean.W.RESID323.WeakAction
public import SFLean.W.RESID323.TensorTesting

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID323
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID219
open SFLean.Full.Contrib.RESID323

theorem CoreProductCoordinatesStatement_of_residuals
    (htotal : SupportedTensorTotalStatement) (hweak : TensorWeakActionStatement) :
    CoreProductCoordinatesStatement := by
  intro U hU a ha j hj
  obtain ⟨v, hv, hc, he⟩ := oneParticle_basis U hU a ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let e := productScalar (fun k => (v k).1) n
  have hon : Orthonormal ℂ e := productScalar_orthonormal _ hv n
  refine ⟨analysisMap e hon, ?_⟩
  intro u hu
  refine ⟨analysisMap_norm e hon u.1 (htotal U hU _ hv hc n u hu), ?_⟩
  intro S
  simp only [analysisMap_apply]
  have henergy := finite_energy_of_labelled_eigenjets
    (productEnergy a) (productJet v n)
    (by simpa only [productJet_scalar] using hon)
    (fun m => (hweak U hU a v he n m).1)
    (fun m => (hweak U hU a v he n m).2)
    u (subset_closure hu) S
  simpa only [productJet_scalar] using henergy

theorem CoreProductCoordinatesStatement_of_coreTesting
    (h : CoreTensorTestingStatement) : CoreProductCoordinatesStatement :=
  CoreProductCoordinatesStatement_of_residuals SupportedTensorTotalStatement_holds
    (TensorWeakActionStatement_of_core h)

theorem TensorWeakActionStatement_holds : TensorWeakActionStatement :=
  TensorWeakActionStatement_of_core CoreTensorTestingStatement_holds

theorem CoreProductCoordinatesStatement_holds :
    SFLean.Full.Contrib.RESID219.CoreProductCoordinatesStatement :=
  CoreProductCoordinatesStatement_of_coreTesting CoreTensorTestingStatement_holds

end SFLean.Full.W.RESID323
