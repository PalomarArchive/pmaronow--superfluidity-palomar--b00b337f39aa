module

public import SFLean.Full.Contrib.AFD.Localization
public import SFLean.W.THX002.KernelPair

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD29
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem localization_weight_eq {g : Geometry} {J : ℕ} {σ : State g J}
    {m : Masks} {l t : LocalizationData g J}
    (hl : localizationRelation σ m l) (ht : localizationRelation σ m t) :
    l.weight = t.weight := by
  funext j
  exact (hl.1 j).trans (ht.1 j).symm

theorem localization_inside_kernel_eq {g : Geometry} {J : ℕ} {σ : State g J}
    {m : Masks} {l t : LocalizationData g J}
    (hl : localizationRelation σ m l) (ht : localizationRelation σ m t)
    (j : Fin (J+1)) (hj : 0 < l.weight j) :
    ∀ᵐ X ∂configLaw g j.val, ∀ᵐ Y ∂configLaw g j.val,
      stateKernel (l.inside j) X Y = stateKernel (t.inside j) X Y := by
  have hw := congrFun (localization_weight_eq hl ht) j
  have hpos : 0 < t.weight j := hw ▸ hj
  filter_upwards [(hl.2 j hj).1, (ht.2 j hpos).1] with X hX hX'
  filter_upwards [hX, hX'] with Y hY hY'
  rw [hY.2, hY'.2, hw]

theorem localization_outside_kernel_eq {g : Geometry} {J : ℕ} {σ : State g J}
    {m : Masks} {l t : LocalizationData g J}
    (hl : localizationRelation σ m l) (ht : localizationRelation σ m t)
    (j : Fin (J+1)) (hj : 0 < l.weight j) :
    ∀ᵐ X ∂configLaw g (J-j.val), ∀ᵐ Y ∂configLaw g (J-j.val),
      stateKernel (l.outside j) X Y = stateKernel (t.outside j) X Y := by
  have hw := congrFun (localization_weight_eq hl ht) j
  have hpos : 0 < t.weight j := hw ▸ hj
  filter_upwards [(hl.2 j hj).2, (ht.2 j hpos).2] with X hX hX'
  filter_upwards [hX, hX'] with Y hY hY'
  rw [hY.2, hY'.2, hw]

/-- The entropies of positive-weight conditionals depend only on the physical kernels. -/
theorem localization_conditional_entropy_eq {p : Parameters} {J : ℕ}
    {σ : State p.geometry J} {m : Masks} {O : Set Point}
    {l t : LocalizationData p.geometry J}
    (hl : localizationRelation σ m l) (ht : localizationRelation σ m t)
    (hvl : localizationValid p O l) (hvt : localizationValid p O t)
    (j : Fin (J+1)) (hj : 0 < l.weight j) :
    entropy (l.inside j) = entropy (t.inside j) ∧
      entropy (l.outside j) = entropy (t.outside j) := by
  have hw := congrFun (localization_weight_eq hl ht) j
  have hpos : 0 < t.weight j := hw ▸ hj
  have hlv := hvl.2.2 j hj
  have htv := hvt.2.2 j hpos
  constructor
  · exact THX002.entropy_eq_of_kernel_eq
      (THW016.stateValid_spectral hlv.1) (THW016.stateValid_spectral htv.1)
      hlv.2.2.1 htv.2.2.1 (localization_inside_kernel_eq hl ht j hj)
  · exact THX002.entropy_eq_of_kernel_eq
      (THW016.stateValid_spectral hlv.2.2.2.1)
      (THW016.stateValid_spectral htv.2.2.2.1)
      hlv.2.2.2.2.2 htv.2.2.2.2.2 (localization_outside_kernel_eq hl ht j hj)

/-- Zero-weight states have no effect on the entropy cost. -/
theorem localization_entropy_cost_eq {p : Parameters} {J : ℕ}
    {σ : State p.geometry J} {m : Masks} {O : Set Point}
    {l t : LocalizationData p.geometry J}
    (hl : localizationRelation σ m l) (ht : localizationRelation σ m t)
    (hvl : localizationValid p O l) (hvt : localizationValid p O t) :
    colorEntropy l + ∑ j, l.weight j * (entropy (l.inside j) + entropy (l.outside j)) =
      colorEntropy t + ∑ j, t.weight j * (entropy (t.inside j) + entropy (t.outside j)) := by
  classical
  have hw := localization_weight_eq hl ht
  have hc : colorEntropy l = colorEntropy t := by simp only [colorEntropy, hw]
  rw [hc]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : 0 < l.weight j
  · obtain ⟨hi, ho⟩ := localization_conditional_entropy_eq hl ht hvl hvt j hj
    rw [hi, ho, congrFun hw j]
  · have hz : l.weight j = 0 := le_antisymm (le_of_not_gt hj) (hvl.1 j)
    simp only [← congrFun hw j, hz, zero_mul]

end SFLean.Full.W.AFD29
