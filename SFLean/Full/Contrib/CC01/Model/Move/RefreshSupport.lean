module

public import SFLean.Full.Contrib.CC01.Model.Move.LabelledPhysical
public import SFLean.Full.Contrib.CC01.Model.Move.PhysicalBorel
public import SFLean.Full.Contrib.CC01.Model.Move.NullTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete

theorem refreshFamily_physicalArea (d : Context) (hs : standing d.parameters)
    (hc : (SFLean.Full.Torus.canonicalModel
      (seed d hs (stateEquiv d.parameters hs))).ConstructionLaws)
    (a : ℕ) (ha : a ∈ Finset.Icc 1 (seed d hs (stateEquiv d.parameters hs)).m)
    (x : Concrete.Coordinates d.parameters) (Γ : SFLean.Full.Routes.AreaSeed d.H)
    (hx : goodCoordinate d hs x)
    (ht : (SFLean.Full.Torus.canonicalModel (seed d hs (stateEquiv d.parameters hs))).accepted
      a (Γ,x) {q | ¬goodCoordinate d hs q} = 0) :
    ∀ᵐ m ∂refreshFamily d hs (stateEquiv d.parameters hs) a (x,Γ),
      physical m ∧ hasArea (source m) ∧ hasArea (destination m) := by
  let e := stateEquiv d.parameters hs
  let S := seed d hs e
  let T := SFLean.Full.Torus.canonicalModel S
  let B : Set (SFLean.Full.NCRI.Move d.count) :=
    {m | ¬(physical m ∧ hasArea (source m) ∧ hasArea (destination m))}
  let D : Set (Concrete.Coordinates d.parameters) := {q | ¬goodCoordinate d hs q}
  let f : SFLean.Full.NCRI.Move d.count → ℝ≥0∞ := B.indicator (fun _ => 1)
  let g : Concrete.Coordinates d.parameters → ℝ≥0∞ := D.indicator (fun _ => 1)
  have hB : MeasurableSet B := (measurableSet_physicalArea d.count).compl
  have hf : Measurable f := measurable_const.indicator hB
  have hD : MeasurableSet D := (measurableSet_goodCoordinate d hs).compl
  have hg : Measurable g := measurable_const.indicator hD
  apply ae_iff.mpr
  change refreshFamily d hs e a (x,Γ) B = 0
  rw [← one_mul (refreshFamily d hs e a (x,Γ) B),← lintegral_indicator_const hB]
  change (∫⁻ m, f m ∂refreshFamily d hs e a (x,Γ)) = 0
  by_cases hgood : x.val.1 ∈ T.good
  · change (∫⁻ m, f m ∂(if x.val.1 ∈ T.good then
        ∑ u, labeledMeasure d hs e x a Γ u else 0)) = 0
    rw [if_pos hgood,lintegral_finsetSum_measure]
    have he := (hc.1 a ha).2.2 x.val.1 hgood Γ g hg (decodeState d.parameters x)
    change (∫⁻ q, g q ∂T.accepted a (Γ,embedState d.parameters x.val.1
      (decodeState d.parameters x))) = _ at he
    rw [embed_decode] at he
    have hzero : (∫⁻ q, g q ∂T.accepted a (Γ,x)) = 0 := by
      change (∫⁻ q, D.indicator (fun _ => (1 : ℝ≥0∞)) q ∂T.accepted a (Γ,x)) = 0
      let μ : Measure (Concrete.Coordinates d.parameters) := T.accepted a (Γ,x)
      have ht0 : μ D = 0 := ht
      change (∫⁻ q, D.indicator (fun _ => (1 : ℝ≥0∞)) q ∂μ) = 0
      rw [lintegral_indicator_const hD,ht0,mul_zero]
    apply le_antisymm _ bot_le
    calc
      _ ≤ ∑ u : SFLean.Surgery.LabeledRoute S.geom (S.rows x.val.1) a,
          (S.fiber x.val.1).qAct u.selected u.perm (fun τ => u.R S.router τ Γ)
            (fun τ ω => g (S.embed x.val.1 ⟨τ,ω⟩))
            (decodeState d.parameters x).matching (decodeState d.parameters x).paths := by
        apply Finset.sum_le_sum
        intro u _
        rw [lintegral_labeledMeasure d hs e x a Γ u f hf]
        unfold SFLean.Surgery.Fiber.qAct lmarginal
        apply _root_.mul_le_mul_right
        rw [div_eq_mul_inv,div_eq_mul_inv]
        apply _root_.mul_le_mul_left
        apply lintegral_mono
        intro fresh
        apply _root_.mul_le_mul_right
        let y : LocalState d.parameters x.val.1 :=
          ⟨SFLean.Surgery.ract (decodeState d.parameters x).matching u.perm,
            Function.updateFinset (decodeState d.parameters x).paths u.selected fresh⟩
        change f (labeledMove d hs e x a u y) ≤ g (embedState d.parameters x.val.1 y)
        by_cases hy : goodCoordinate d hs (embedState d.parameters x.val.1 y)
        · have hp := physical_labeledMove_of_selected d hs x a u y hx.1 hy.1 rfl
            (fun i hi => dif_neg hi)
          have hh : labeledMove d hs e x a u y ∉ B := by
            exact not_not_intro ⟨hp,hx.2,hy.2⟩
          rw [show f (labeledMove d hs e x a u y) = 0 from Set.indicator_of_notMem hh _]
          exact bot_le
        · rw [show g (embedState d.parameters x.val.1 y) = 1 from Set.indicator_of_mem hy _]
          exact Set.indicator_le_self B (fun _ => (1 : ℝ≥0∞)) _
      _ = _ := he.symm
      _ = 0 := hzero
  · change (∫⁻ m, f m ∂(if x.val.1 ∈ T.good then
        ∑ u, labeledMeasure d hs e x a Γ u else 0)) = 0
    rw [if_neg hgood,lintegral_zero_measure]

end SFLean.Full.Contrib.CC01.Model.Move
