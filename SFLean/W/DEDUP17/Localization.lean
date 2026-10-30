module

public import SFLean.W.DEDUP17.KernelInvariance
public import SFLean.W.AFD29.Uniqueness

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP17
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem functional_eq_of_kernel_eq {p : Parameters} {j : ℕ} {O : Set Point}
    {σ ρ : State p.geometry j} (hσ : stateValid (radius p) O σ)
    (hρ : stateValid (radius p) O ρ) (hkσ : finiteKinetic σ) (hkρ : finiteKinetic ρ)
    (hsσ : finiteEntropy σ) (hsρ : finiteEntropy ρ)
    (he : ∀ᵐ X ∂configLaw p.geometry j, ∀ᵐ Y ∂configLaw p.geometry j,
      stateKernel σ X Y = stateKernel ρ X Y) (W : Point → ℝ) (_hW : boundedField W) :
    functional p W σ = functional p W ρ := by
  have hσs := ACAL06.spectralValid_of_valid hσ
  have hρs := ACAL06.spectralValid_of_valid hρ
  unfold functional expect
  rw [stateKinetic_eq_of_kernel_eq hσ hρ hkσ hkρ he,
    positionLaw_eq_of_kernel_eq hσs hρs he,
    THX002.entropy_eq_of_kernel_eq hσs hρs hsσ hsρ he]

theorem localization_conditional_kinetic_eq {p : Parameters} {J : ℕ}
    {σ : State p.geometry J} {m : Masks} {O : Set Point}
    {l t : LocalizationData p.geometry J}
    (hl : localizationRelation σ m l) (ht : localizationRelation σ m t)
    (hvl : localizationValid p O l) (hvt : localizationValid p O t)
    (j : Fin (J+1)) (hj : 0 < l.weight j) :
    stateKinetic (l.inside j) = stateKinetic (t.inside j) ∧
      stateKinetic (l.outside j) = stateKinetic (t.outside j) := by
  have hw := congrFun (AFD29.localization_weight_eq hl ht) j
  have hlv := hvl.2.2 j hj
  have htv := hvt.2.2 j (hw ▸ hj)
  exact ⟨stateKinetic_eq_of_kernel_eq hlv.1 htv.1 hlv.2.1 htv.2.1
      (AFD29.localization_inside_kernel_eq hl ht j hj),
    stateKinetic_eq_of_kernel_eq hlv.2.2.2.1 htv.2.2.2.1 hlv.2.2.2.2.1 htv.2.2.2.2.1
      (AFD29.localization_outside_kernel_eq hl ht j hj)⟩

theorem localization_conditional_position_eq {p : Parameters} {J : ℕ}
    {σ : State p.geometry J} {m : Masks} {O : Set Point}
    {l t : LocalizationData p.geometry J}
    (hl : localizationRelation σ m l) (ht : localizationRelation σ m t)
    (hvl : localizationValid p O l) (hvt : localizationValid p O t)
    (j : Fin (J+1)) (hj : 0 < l.weight j) :
    positionLaw (l.inside j) = positionLaw (t.inside j) ∧
      positionLaw (l.outside j) = positionLaw (t.outside j) := by
  have hw := congrFun (AFD29.localization_weight_eq hl ht) j
  have hlv := hvl.2.2 j hj
  have htv := hvt.2.2 j (hw ▸ hj)
  exact ⟨positionLaw_eq_of_kernel_eq (ACAL06.spectralValid_of_valid hlv.1)
      (ACAL06.spectralValid_of_valid htv.1)
      (AFD29.localization_inside_kernel_eq hl ht j hj),
    positionLaw_eq_of_kernel_eq (ACAL06.spectralValid_of_valid hlv.2.2.2.1)
      (ACAL06.spectralValid_of_valid htv.2.2.2.1)
      (AFD29.localization_outside_kernel_eq hl ht j hj)⟩

theorem localization_kinetic_sum_eq {p : Parameters} {J : ℕ}
    {σ : State p.geometry J} {m : Masks} {O : Set Point}
    {l t : LocalizationData p.geometry J}
    (hl : localizationRelation σ m l) (ht : localizationRelation σ m t)
    (hvl : localizationValid p O l) (hvt : localizationValid p O t) :
    (∑ j, l.weight j * (stateKinetic (l.inside j) + stateKinetic (l.outside j))) =
      ∑ j, t.weight j * (stateKinetic (t.inside j) + stateKinetic (t.outside j)) := by
  apply Finset.sum_congr rfl
  intro j _
  have hw := congrFun (AFD29.localization_weight_eq hl ht) j
  by_cases hj : 0 < l.weight j
  · obtain ⟨hi, ho⟩ := localization_conditional_kinetic_eq hl ht hvl hvt j hj
    rw [hi, ho, hw]
  · have hz : l.weight j = 0 := le_antisymm (le_of_not_gt hj) (hvl.1 j)
    simp only [← hw, hz, zero_mul]

theorem localization_functional_sum_eq {p : Parameters} {J : ℕ}
    {σ : State p.geometry J} {m : Masks} {O : Set Point}
    {l t : LocalizationData p.geometry J}
    (hl : localizationRelation σ m l) (ht : localizationRelation σ m t)
    (hvl : localizationValid p O l) (hvt : localizationValid p O t)
    (W : Point → ℝ) (hW : boundedField W) :
    (∑ j, l.weight j * (functional p W (l.inside j) + functional p W (l.outside j))) =
      ∑ j, t.weight j * (functional p W (t.inside j) + functional p W (t.outside j)) := by
  apply Finset.sum_congr rfl
  intro j _
  have hw := congrFun (AFD29.localization_weight_eq hl ht) j
  by_cases hj : 0 < l.weight j
  · have hlv := hvl.2.2 j hj
    have htv := hvt.2.2 j (hw ▸ hj)
    rw [functional_eq_of_kernel_eq hlv.1 htv.1 hlv.2.1 htv.2.1 hlv.2.2.1 htv.2.2.1
        (AFD29.localization_inside_kernel_eq hl ht j hj) W hW,
      functional_eq_of_kernel_eq hlv.2.2.2.1 htv.2.2.2.1 hlv.2.2.2.2.1 htv.2.2.2.2.1
        hlv.2.2.2.2.2 htv.2.2.2.2.2 (AFD29.localization_outside_kernel_eq hl ht j hj) W hW, hw]
  · have hz : l.weight j = 0 := le_antisymm (le_of_not_gt hj) (hvl.1 j)
    simp only [← hw, hz, zero_mul]

end SFLean.Full.W.DEDUP17
