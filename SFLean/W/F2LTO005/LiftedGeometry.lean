module

public import SFLean.Full.Fix2.LTOR.MassNodes
public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO005
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

def projectCurve (p : SlabParams) (b : C(Time, R3)) : RowPath p :=
  ⟨fun s => project (side p) (b s), by unfold project; fun_prop⟩

theorem continuous_projectCurve (p : SlabParams) : Continuous (projectCurve p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => project (side p) (z.1 z.2))
  unfold project
  fun_prop

theorem lift_projectCurve_sub (p : SlabParams) (b : C(Time, R3)) (s t : Time) :
    lift p (projectCurve p b) s - lift p (projectCurve p b) t = b s - b t := by
  let L := side p
  let : Fact (0 < L.val) := ⟨L.property⟩
  have hl : isLift L (projectCurve p b) (lift p (projectCurve p b)) :=
    Classical.epsilon_spec ⟨b, fun _ _ => rfl⟩
  ext c
  have hc (u : Time) :
      ((lift p (projectCurve p b) u c - b u c : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub, hl u c]
    change (b u c : AddCircle L.val) - (b u c : AddCircle L.val) = 0
    exact sub_self _
  have hh := (AddCircle.isCoveringMap_coe L.val).const_of_comp
    (show Continuous (fun u : Time => lift p (projectCurve p b) u c - b u c) by fun_prop)
    (fun u v => (hc u).trans (hc v).symm) s t
  change lift p (projectCurve p b) s c - lift p (projectCurve p b) t c = b s c - b t c
  linarith

def euclideanDiameter (b : C(Time, R3)) (A : Set Time) : ℝ :=
  sSup {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖b u-b v‖}

theorem diameterOn_projectCurve (p : SlabParams) (b : C(Time, R3)) (A : Set Time) :
    diameterOn p (projectCurve p b) A = euclideanDiameter b A := by
  unfold diameterOn euclideanDiameter
  simp_rw [lift_projectCurve_sub]

theorem continuous_euclideanDiameter (A : Set Time) (hA : IsCompact A) :
    Continuous (fun b : C(Time, R3) => euclideanDiameter b A) := by
  have heq (b : C(Time, R3)) : {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖b u-b v‖} =
      (fun z : Time × Time => ‖b z.1-b z.2‖) '' (A ×ˢ A) := by
    ext d
    simp only [mem_ofPred_eq, mem_image, mem_prod]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨(u,v), ⟨hu,hv⟩, rfl⟩
    · rintro ⟨⟨u,v⟩, ⟨hu,hv⟩, rfl⟩
      exact ⟨u,hu,v,hv,rfl⟩
  simp only [euclideanDiameter, heq]
  apply (hA.prod hA).continuous_sSup
  change Continuous (fun z : C(Time, R3) × (Time × Time) => ‖z.1 z.2.1-z.1 z.2.2‖)
  fun_prop

theorem continuous_meshDiameter (p : SlabParams) (k : ℕ) :
    Continuous (fun b : C(Time, R3) => euclideanDiameter b (meshWindow p k)) := by
  apply continuous_euclideanDiameter
  apply IsClosed.isCompact
  exact (isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const)

theorem continuous_firstDiameter (p : SlabParams) :
    Continuous (fun b : C(Time, R3) => euclideanDiameter b (firstWindow p)) :=
  continuous_euclideanDiameter _ (isClosed_le continuous_subtype_val continuous_const).isCompact

theorem continuous_lastDiameter (p : SlabParams) :
    Continuous (fun b : C(Time, R3) => euclideanDiameter b (lastWindow p)) :=
  continuous_euclideanDiameter _ (isClosed_le continuous_const continuous_subtype_val).isCompact

theorem measurable_halfMinus_projectCurve (p : SlabParams) (y : Torus (side p)) :
    MeasurableSet {b : C(Time, R3) | halfMinus p y (projectCurve p b)} := by
  have hbound : IsClosed {b : C(Time, R3) |
      ∀ s : Time, s.val ≤ 1/2 → ‖b s-b zeroTime‖ ≤ 20} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  have hosc (k : ℕ) : Continuous (fun b : C(Time, R3) =>
      euclideanDiameter b (meshWindow p k) / r p) :=
    (continuous_meshDiameter p k).div_const _
  have hsum : Continuous (fun b : C(Time, R3) =>
      (∑ k ∈ Finset.range (mt p), (1+euclideanDiameter b (meshWindow p k)/r p)^3) /
        (mt p : ℝ)) := by
    exact (continuous_finsetSum _ fun k _ => (continuous_const.add (hosc k)).pow 3).div_const _
  have hmax : MeasurableSet {b : C(Time, R3) |
      ∀ k ∈ Finset.range (mt p), euclideanDiameter b (meshWindow p k)/r p ≤
        D p ^ (1/12 : ℝ)} :=
    (Measurable.forall fun k => Measurable.forall fun _ =>
      measurableSet_setOfPred.mp (measurableSet_le (hosc k).measurable measurable_const)).setOf
  have hend : MeasurableSet {b : C(Time, R3) | projectCurve p b zeroTime = y} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval zeroTime).comp
      (continuous_projectCurve p).measurable) measurable_const
  simpa only [halfMinus, SFLean.Full.Torus.oscillation, diameterOn_projectCurve, lift_projectCurve_sub,
    ofPred_and] using hend.inter (hbound.measurableSet.inter (hmax.inter
      ((measurableSet_le hsum.measurable measurable_const).inter
        (measurableSet_le (continuous_firstDiameter p).measurable measurable_const))))

theorem measurable_halfPlus_projectCurve (p : SlabParams) (y : Torus (side p)) :
    MeasurableSet {b : C(Time, R3) | halfPlus p y (projectCurve p b)} := by
  have hbound : IsClosed {b : C(Time, R3) |
      ∀ s : Time, 1/2 ≤ s.val → ‖b s-b oneTime‖ ≤ 20} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  have hosc (k : ℕ) : Continuous (fun b : C(Time, R3) =>
      euclideanDiameter b (meshWindow p k) / r p) :=
    (continuous_meshDiameter p k).div_const _
  have hsum : Continuous (fun b : C(Time, R3) =>
      (∑ k ∈ Finset.Ico (mt p) (2*mt p), (1+euclideanDiameter b (meshWindow p k)/r p)^3) /
        (mt p : ℝ)) := by
    exact (continuous_finsetSum _ fun k _ => (continuous_const.add (hosc k)).pow 3).div_const _
  have hmax : MeasurableSet {b : C(Time, R3) |
      ∀ k ∈ Finset.Ico (mt p) (2*mt p), euclideanDiameter b (meshWindow p k)/r p ≤
        D p ^ (1/12 : ℝ)} :=
    (Measurable.forall fun k => Measurable.forall fun _ =>
      measurableSet_setOfPred.mp (measurableSet_le (hosc k).measurable measurable_const)).setOf
  have hend : MeasurableSet {b : C(Time, R3) | projectCurve p b oneTime = y} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval oneTime).comp
      (continuous_projectCurve p).measurable) measurable_const
  simpa only [halfPlus, SFLean.Full.Torus.oscillation, diameterOn_projectCurve, lift_projectCurve_sub,
    ofPred_and] using hend.inter (hbound.measurableSet.inter (hmax.inter
      ((measurableSet_le hsum.measurable measurable_const).inter
        (measurableSet_le (continuous_lastDiameter p).measurable measurable_const))))

theorem measurable_avoidance (p : SlabParams) (η : RowPath p)
    (A : Set Time) (hA : IsCompact A) :
    MeasurableSet {ω : RowPath p | ∀ s ∈ A, r p < torusDistance (side p) (ω s) (η s)} := by
  rcases eq_empty_or_nonempty A with rfl | hne
  · simp
  let f (ω : RowPath p) (s : Time) := torusDistance (side p) (ω s) (η s)
  have hf : Continuous (Function.uncurry f) := by
    dsimp [f, Function.uncurry, torusDistance]
    fun_prop
  have hc := hA.continuous_sInf (f := f) hf
  have heq : {ω : RowPath p | ∀ s ∈ A, r p < f ω s} =
      {ω : RowPath p | r p < sInf (f ω '' A)} := by
    ext ω
    exact (hA.lt_sInf_iff_of_continuous hne
      (hf.comp (continuous_const.prodMk continuous_id)).continuousOn (r p)).symm
  change MeasurableSet {ω : RowPath p | ∀ s ∈ A, r p < f ω s}
  rw [heq]
  exact measurableSet_lt measurable_const hc.measurable

theorem measurable_frozenAvoidance (p : SlabParams) (E : Exposed p)
    (A : Set Time) (hA : IsCompact A) :
    MeasurableSet {ω : RowPath p | ∀ k j η, E.2.2.2 k = Sum.inr (j,η) →
      ∀ s ∈ A, r p < torusDistance (side p) (ω s) (η s)} := by
  refine (Measurable.forall fun k => ?_).setOf
  apply measurableSet_setOfPred.mp
  cases he : E.2.2.2 k with
  | inl a => simp
  | inr q =>
      convert measurable_avoidance p q.2 A hA using 1
      ext ω
      constructor
      · intro h
        exact h q.1 q.2 (congrArg Sum.inr q.eta.symm)
      · intro h j η heq
        have hη : q.2 = η := congrArg Prod.snd (Sum.inr.inj heq)
        rw [← hη]
        exact h

theorem continuous_minusReparam : Continuous (fun b : C(Time, R3) =>
    b.comp ⟨minusTime, by unfold minusTime; fun_prop⟩) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => z.1 (minusTime z.2))
  unfold minusTime
  fun_prop

theorem continuous_plusReparam : Continuous (fun b : C(Time, R3) =>
    b.comp ⟨plusTime, by unfold plusTime; fun_prop⟩) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => z.1 (plusTime z.2))
  unfold plusTime
  fun_prop

theorem measurable_minusSuccess (p : SlabParams) (E : Exposed p) (i : Row p) :
    MeasurableSet {b : C(Time, R3) | minusSuccess p E i (minusExtension p b)} := by
  have hm : Measurable (minusExtension p) :=
    (continuous_projectCurve p).measurable.comp continuous_minusReparam.measurable
  have hh := (measurable_halfMinus_projectCurve p (E.1.1 i)).preimage
    continuous_minusReparam.measurable
  have ha := (measurable_frozenAvoidance p E {s : Time | s.val ≤ 1/2}
    (isClosed_le continuous_subtype_val continuous_const).isCompact).preimage hm
  exact hh.inter ha

theorem measurable_plusSuccess (p : SlabParams) (E : Exposed p) (j : Row p) :
    MeasurableSet {b : C(Time, R3) | plusSuccess p E j (plusExtension p b)} := by
  have hm : Measurable (plusExtension p) :=
    (continuous_projectCurve p).measurable.comp continuous_plusReparam.measurable
  have hh := (measurable_halfPlus_projectCurve p (E.1.2 j)).preimage
    continuous_plusReparam.measurable
  have ha := (measurable_frozenAvoidance p E {s : Time | 1/2 ≤ s.val}
    (isClosed_le continuous_const continuous_subtype_val).isCompact).preimage hm
  exact hh.inter ha

end SFLean.Full.W.F2LTO005
