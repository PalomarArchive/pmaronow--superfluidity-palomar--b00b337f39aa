module

public import SFLean.Full.Contrib.CFD33.TensorCoordinates
public import SFLean.W.CFD33.ColorRegister
public import SFLean.W.AFD29.ColorEntropy

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.CFD33
open Thermal.Energy Thermal.Spatial
open Contrib.CFD33

/-- The entire register entropy bound on the actual normalized masked operators. -/
theorem colorEntropy_le_conditionals {p : Parameters} {J : ℕ} {O : Set Point} {m : Masks}
    {σ : State p.geometry J} {l : LocalizationData p.geometry J}
    {I B : Type*} (a : HilbertBasis I ℂ (Register (J+1) (Scalar p.geometry J)))
    (b : HilbertBasis B ℂ (Scalar p.geometry J))
    (hm : masksValid p.geometry O m) (hσ : stateValid (radius p) univ σ)
    (hS : finiteEntropy σ) (hl : localizationRelation σ m l) :
    entropy σ ≤ colorEntropy l + ∑ j, if 0 < l.weight j then
      l.weight j * Entropy.entropy b (nativeConditional hm σ l.weight j) else 0 := by
  have hinput := colorOperator_density_entropy a hm hσ hS
  have hw (i) : Entropy.sectorWeight a registerProjection
      (registerOperator (THW071.colorSectorMap hm) (THX002.stateOperator σ)) i = l.weight i :=
    (colorRegister_weight a hm hσ i).trans (hl.1 i).symm
  have hwe : Entropy.sectorWeight a registerProjection
      (registerOperator (THW071.colorSectorMap hm) (THX002.stateOperator σ)) = l.weight :=
    funext hw
  obtain ⟨_, _, hbound⟩ := AFD29.sectorEntropyBound a (J+1) registerProjection
    (Nat.succ_pos J) registerProjection_orthogonal _ hinput.1 hinput.2.1
  rw [hinput.2.2, hwe, AFD29.shannon_eq_colorEntropy] at hbound
  apply hbound.trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : 0 < l.weight j
  · rw [ite_eq_left hj, ite_eq_left hj, (colorConditional_facts a b hm hσ hS hl j hj).2.2]
    rfl
  · rw [ite_eq_right hj, ite_eq_right hj]

theorem conditional_entropy_le_marginals {p : Parameters} {J : ℕ} {O : Set Point}
    {l : LocalizationData p.geometry J} {j : Fin (J+1)}
    (d : TensorCoordinates p.geometry J j)
    {B : Type*} (b : HilbertBasis B ℂ (Scalar p.geometry J))
    (Q : Scalar p.geometry J →L[ℂ] Scalar p.geometry J)
    (hQ : Entropy.Density b Q) (hF : Entropy.FiniteEntropy b Q)
    (hv : localizationValid p O l) (hj : 0 < l.weight j)
    (hL : Entropy.Marginal (Equiv.refl _) (jointOperator d Q) (insideOperator d l))
    (hR : Entropy.Marginal (Equiv.prodComm ℕ ℕ) (jointOperator d Q) (outsideOperator d l)) :
    Entropy.entropy b Q ≤ entropy (l.inside j) + entropy (l.outside j) := by
  have hJoint := AFD29.isometryEntropy b (Entropy.coordinateBasis _) d.joint Q hQ hF
  have hInside := AFD29.embeddedState_entropy (l.inside j) d.inside
    (THW016.stateValid_spectral (hv.2.2 j hj).1) (hv.2.2 j hj).2.2.1
  have hOutside := AFD29.embeddedState_entropy (l.outside j) d.outside
    (THW016.stateValid_spectral (hv.2.2 j hj).2.2.2.1) (hv.2.2 j hj).2.2.2.2.2
  have h := AFD29.coordinateSubadditivity (jointOperator d Q)
    (insideOperator d l) (outsideOperator d l)
    hJoint.1 hInside.1 hOutside.1 hL hR hJoint.2.1 hInside.2.1 hOutside.2.1
  simpa only [jointOperator, insideOperator, outsideOperator,
    hJoint.2.2, hInside.2.2, hOutside.2.2] using h

/-- Closing reduction with one physical partial-trace dictionary still explicit. -/
theorem ColorEntropyStatement_of_residuals
    (hTensor : ColorTensorMarginalsStatement) : Contrib.CFD.ColorEntropyStatement := by
  intro _hSSA _hIso p hp _hDomain J O m σ l hm hσ hk hS hl hv
  let a := OAI.HardSphere.Density.basis (Register (J+1) (Scalar p.geometry J))
  let b := OAI.HardSphere.Density.basis (Scalar p.geometry J)
  have hbound := colorEntropy_le_conditionals a b hm hσ hS hl
  apply hbound.trans
  refine add_le_add le_rfl (Finset.sum_le_sum ?_)
  intro j _
  by_cases hj : 0 < l.weight j
  · rw [ite_eq_left hj]
    obtain ⟨hD, hF, _⟩ := colorConditional_facts a b hm hσ hS hl j hj
    obtain ⟨d, hL, hR⟩ := hTensor p hp J O m σ l hm hσ hk hl hv j hj
    exact mul_le_mul_of_nonneg_left
      (conditional_entropy_le_marginals d b _ hD hF hv hj hL hR) (hv.1 j)
  · have hz : l.weight j = 0 := le_antisymm (le_of_not_gt hj) (hv.1 j)
    simp only [hz, lt_self_iff_false, ite_false, zero_mul, le_refl]

end SFLean.Full.W.CFD33
