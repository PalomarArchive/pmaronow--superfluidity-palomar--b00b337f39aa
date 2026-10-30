module

public import SFLean.Full.Torus.Exposure
public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! Measurable centered torus lifts and the two half-event tests. -/

noncomputable section
open MeasureTheory Set
open scoped Topology BigOperators ENNReal

namespace SFLean.Full.W.LTX011
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def projectedCurve (L : Length) (z : C(Time, R3)) : C(Time, Torus L) :=
  ⟨fun t => project L (z t), by unfold project; fun_prop⟩

theorem measurable_projectedCurve (L : Length) : Measurable (projectedCurve L) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => project L (z.1 z.2))
  unfold project
  fun_prop

theorem projectedCurve_surjective (L : Length) : Function.Surjective (projectedCurve L) := by
  intro x
  obtain ⟨z, hz⟩ := lift_exists L x
  exact ⟨z, by ext t c; exact hz t c⟩

theorem lift_sub_eq (L : Length) (x : C(Time, Torus L))
    (z : C(Time, R3)) (hz : isLift L x z) (u v : Time) :
    liftedPath L x u - liftedPath L x v = z u - z v := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  have hx : isLift L x (liftedPath L x) := Classical.epsilon_spec (lift_exists L x)
  ext c
  have hc (t : Time) :
      ((liftedPath L x t c - z t c : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub, hx t c, hz t c, sub_self]
  have hh := (AddCircle.isCoveringMap_coe L.val).const_of_comp
    (show Continuous (fun t : Time => liftedPath L x t c - z t c) by fun_prop)
    (fun s t => (hc s).trans (hc t).symm) u v
  change liftedPath L x u c - liftedPath L x v c = z u c - z v c
  linarith

def centeredLift (L : Length) (x : C(Time, Torus L)) : C(Time, R3) :=
  ⟨fun t => liftedPath L x t - liftedPath L x zeroTime, by fun_prop⟩

theorem measurable_centeredLift (L : Length) : Measurable (centeredLift L) := by
  apply ((measurable_projectedCurve L).measurable_comp_iff_of_surjective
    (projectedCurve_surjective L)).mp
  have he : centeredLift L ∘ projectedCurve L =
      fun z : C(Time, R3) => (⟨fun t => z t - z zeroTime, by fun_prop⟩ : C(Time, R3)) := by
    funext z
    apply ContinuousMap.ext
    intro t
    exact lift_sub_eq L (projectedCurve L z) z (fun _ _ => rfl) t zeroTime
  rw [he]
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => z.1 z.2 - z.1 zeroTime)
  fun_prop

def curveDiameter (A : Set Time) (z : C(Time, R3)) : ℝ :=
  sSup {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖z u - z v‖}

theorem continuous_curveDiameter (A : Set Time) (hA : IsCompact A) :
    Continuous (curveDiameter A) := by
  have he (z : C(Time, R3)) : {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖z u - z v‖} =
      (fun uv : Time × Time => ‖z uv.1 - z uv.2‖) '' (A ×ˢ A) := by
    ext d
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨(u,v), ⟨hu,hv⟩, rfl⟩
    · rintro ⟨⟨u,v⟩, ⟨hu,hv⟩, rfl⟩
      exact ⟨u,hu,v,hv,rfl⟩
  change Continuous (fun z : C(Time, R3) =>
    sSup {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖z u - z v‖})
  simp_rw [he]
  apply (hA.prod hA).continuous_sSup
  change Continuous (fun z : C(Time, R3) × (Time × Time) =>
    ‖z.1 z.2.1 - z.1 z.2.2‖)
  fun_prop

theorem measurable_diameterOn (p : SlabParams) (A : Set Time) (hA : IsCompact A) :
    Measurable (fun x => diameterOn p x A) := by
  have he (x : RowPath p) : diameterOn p x A = curveDiameter A (centeredLift (side p) x) := by
    simp only [curveDiameter, centeredLift, ContinuousMap.coe_mk, sub_sub_sub_cancel_right,
      diameterOn, lift]
  simp_rw [he]
  exact (continuous_curveDiameter A hA).measurable.comp (measurable_centeredLift (side p))

theorem measurableSet_confinement (p : SlabParams) (A : Set Time) (a : Time) :
    MeasurableSet {x : RowPath p | ∀ t ∈ A, ‖lift p x t - lift p x a‖ ≤ 20} := by
  have hc : IsClosed {z : C(Time, R3) | ∀ t ∈ A, ‖z t - z a‖ ≤ 20} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  have hm := hc.measurableSet.preimage (measurable_centeredLift (side p))
  simpa only [preimage_ofPred_eq, centeredLift, ContinuousMap.coe_mk,
    sub_sub_sub_cancel_right, lift] using hm

theorem measurable_oscillation (p : SlabParams) (k : ℕ) :
    Measurable (fun x => oscillation p x k) := by
  apply (measurable_diameterOn p (meshWindow p k) ?_).div_const
  apply IsClosed.isCompact
  exact (isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const)

theorem measurableSet_halfMinus (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfMinus p z.1 z.2} := by
  have he : MeasurableSet {z : Torus (side p) × RowPath p | z.2 zeroTime = z.1} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval zeroTime).comp measurable_snd)
      measurable_fst
  have hc := measurableSet_confinement p {t | t.val ≤ 1/2} zeroTime
  have hm : MeasurableSet {x : RowPath p |
      ∀ k ∈ Finset.range (mt p), oscillation p x k ≤ D p ^ (1/12 : ℝ)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_oscillation p k) measurable_const
  have ha : Measurable (fun x : RowPath p =>
      (∑ k ∈ Finset.range (mt p), (1 + oscillation p x k)^3) / (mt p : ℝ)) :=
    (Finset.measurable_sum _ fun k _ =>
      (measurable_const.add (measurable_oscillation p k)).pow_const 3).div_const _
  have hw : MeasurableSet {x : RowPath p | diameterOn p x (firstWindow p) ≤ s0 p/8} :=
    measurableSet_le (measurable_diameterOn p (firstWindow p)
    ((isClosed_le continuous_subtype_val continuous_const).isCompact)) measurable_const
  exact he.inter ((hc.preimage measurable_snd).inter ((hm.preimage measurable_snd).inter
    (((measurableSet_le ha measurable_const).preimage measurable_snd).inter
      (hw.preimage measurable_snd))))

theorem measurableSet_halfPlus (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfPlus p z.1 z.2} := by
  have he : MeasurableSet {z : Torus (side p) × RowPath p | z.2 oneTime = z.1} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval oneTime).comp measurable_snd)
      measurable_fst
  have hc := measurableSet_confinement p {t | 1/2 ≤ t.val} oneTime
  have hm : MeasurableSet {x : RowPath p |
      ∀ k ∈ Finset.Ico (mt p) (2*mt p), oscillation p x k ≤ D p ^ (1/12 : ℝ)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_oscillation p k) measurable_const
  have ha : Measurable (fun x : RowPath p =>
      (∑ k ∈ Finset.Ico (mt p) (2*mt p), (1 + oscillation p x k)^3) / (mt p : ℝ)) :=
    (Finset.measurable_sum _ fun k _ =>
      (measurable_const.add (measurable_oscillation p k)).pow_const 3).div_const _
  have hw : MeasurableSet {x : RowPath p | diameterOn p x (lastWindow p) ≤ s0 p/8} :=
    measurableSet_le (measurable_diameterOn p (lastWindow p)
    ((isClosed_le continuous_const continuous_subtype_val).isCompact)) measurable_const
  exact he.inter ((hc.preimage measurable_snd).inter ((hm.preimage measurable_snd).inter
    (((measurableSet_le ha measurable_const).preimage measurable_snd).inter
      (hw.preimage measurable_snd))))

end SFLean.Full.W.LTX011
