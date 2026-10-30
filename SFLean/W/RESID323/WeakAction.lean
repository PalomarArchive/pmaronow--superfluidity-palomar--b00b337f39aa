module

public import SFLean.Full.Contrib.RESID323.Tensor
public import SFLean.W.RESID207.TensorCore

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID323
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID219
open SFLean.Full.Contrib.RESID323

theorem productJet_mem (U : Set Point) (v : ℕ → Jet (.container U) 1)
    (hv : ∀ k, v k ∈ formDomain (.container U) (-1) 1 univ true)
    (n : ℕ) (m : ProductIndex (n + 1)) :
    productJet v n m ∈ formDomain (.container U) (-1) (n + 1) univ false := by
  induction n with
  | zero => exact bosonicDomain_subset_labelled _ _ _ _ (hv (m 0))
  | succ n ih =>
    apply RESID207.tensorJet_domain (u := productJet v n (Fin.init m))
      (v := v (m (Fin.last (n + 1)))) ?_ (ih (Fin.init m))
      (hv (m (Fin.last (n + 1))))
    intro x _ y _
    dsimp [distance]
    linarith [Real.sqrt_nonneg (∑ c : Fin 3, (x c - y c) ^ 2)]

theorem formPair_zero {g : Geometry} {j : ℕ} (u v : Jet g j) :
    formPair (fun _ => 0) u v = ∑ p, inner ℂ (u.2 p) (v.2 p) := by
  simp [formPair, particleSum]

theorem continuous_formPair_zero {g : Geometry} {j : ℕ} (v : Jet g j) :
    Continuous (fun u : Jet g j => formPair (fun _ => 0) u v) := by
  simp only [formPair_zero]
  apply continuous_finsetSum
  intro p _
  exact (((continuous_apply p).comp continuous_snd).inner continuous_const)

theorem TensorWeakActionStatement_of_core (h : CoreTensorTestingStatement) :
    TensorWeakActionStatement := by
  intro U hU a v he n m
  refine ⟨productJet_mem U v (fun k => (he k).1) n m, ?_⟩
  intro u hu
  apply closure_minimal (h U hU a v he n m) ?_ hu
  apply isClosed_eq (continuous_formPair_zero _)
  exact continuous_const.mul (continuous_fst.inner continuous_const)

end SFLean.Full.W.RESID323
