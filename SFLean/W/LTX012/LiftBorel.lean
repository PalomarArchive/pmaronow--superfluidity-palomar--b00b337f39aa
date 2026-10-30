module

public import SFLean.Full.Torus.Exposure
public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology BigOperators

namespace SFLean.Full.W.LTX012
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def projectCurve (L : Length) (z : C(Time, R3)) : C(Time, Torus L) :=
  ⟨fun t => project L (z t), by unfold project; fun_prop⟩

def centeredLift (L : Length) (x : C(Time, Torus L)) : C(Time, R3) :=
  ⟨fun t => liftedPath L x t - liftedPath L x zeroTime, by fun_prop⟩

theorem centeredLift_eq_of_lift (L : Length) (x : C(Time, Torus L))
    (z : C(Time, R3)) (hz : isLift L x z) :
    centeredLift L x = ⟨fun t => z t - z zeroTime, by fun_prop⟩ := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  have hx : isLift L x (liftedPath L x) := Classical.epsilon_spec (lift_exists L x)
  ext t c
  have hc (s : Time) :
      ((liftedPath L x s c - z s c : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub, hx s c, hz s c, sub_self]
  have hh := (AddCircle.isCoveringMap_coe L.val).const_of_comp
    (show Continuous (fun s : Time => liftedPath L x s c - z s c) by fun_prop)
    (fun s t => (hc s).trans (hc t).symm) zeroTime t
  change liftedPath L x t c - liftedPath L x zeroTime c = z t c - z zeroTime c
  linarith

theorem measurable_centeredLift (L : Length) : Measurable (centeredLift L) := by
  have hq : Measurable (projectCurve L) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : C(Time, R3) × Time => project L (z.1 z.2))
    unfold project
    fun_prop
  have hsurj : Function.Surjective (projectCurve L) := by
    intro x
    obtain ⟨z, hz⟩ := lift_exists L x
    exact ⟨z, by ext t c; exact hz t c⟩
  apply (hq.measurable_comp_iff_of_surjective hsurj).mp
  have he : centeredLift L ∘ projectCurve L =
      fun z : C(Time, R3) => ⟨fun t => z t - z zeroTime, by fun_prop⟩ := by
    funext z
    exact centeredLift_eq_of_lift L (projectCurve L z) z (fun _ _ => rfl)
  rw [he]
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => z.1 z.2 - z.1 zeroTime)
  fun_prop

theorem centeredLift_sub (L : Length) (x : C(Time, Torus L)) (u v : Time) :
    centeredLift L x u - centeredLift L x v = liftedPath L x u - liftedPath L x v := by
  change (liftedPath L x u - liftedPath L x zeroTime) -
    (liftedPath L x v - liftedPath L x zeroTime) = _
  abel

theorem measurable_diameterOn (p : SlabParams) {A : Set Time} (hA : IsCompact A) :
    Measurable (fun x => diameterOn p x A) := by
  have hcont : Continuous (fun z : C(Time, R3) =>
      sSup ((fun uv : Time × Time => ‖z uv.1 - z uv.2‖) '' (A ×ˢ A))) :=
    (hA.prod hA).continuous_sSup (by fun_prop)
  convert hcont.measurable.comp (measurable_centeredLift (side p)) using 1
  funext x
  unfold diameterOn
  congr 1
  ext d
  simp only [mem_ofPred_eq, mem_image, mem_prod, Prod.exists,
    centeredLift_sub, lift]
  aesop

theorem measurableSet_liftBound (p : SlabParams) (A : Set Time) (t : Time) (C : ℝ) :
    MeasurableSet {x : RowPath p | ∀ s ∈ A, ‖lift p x s - lift p x t‖ ≤ C} := by
  have hclosed : IsClosed {z : C(Time, R3) | ∀ s ∈ A, ‖z s - z t‖ ≤ C} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  convert hclosed.measurableSet.preimage (measurable_centeredLift (side p)) using 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, centeredLift_sub, lift]

theorem measurable_oscillation (p : SlabParams) (k : ℕ) :
    Measurable (fun x => oscillation p x k) := by
  apply (measurable_diameterOn p ?_).div_const
  exact (isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const) |>.isCompact

theorem measurableSet_meshTests (p : SlabParams) (S : Finset ℕ)
    {A : Set Time} (hA : IsCompact A) :
    MeasurableSet {x : RowPath p |
      (∀ k ∈ S, oscillation p x k ≤ D p ^ (1/12 : ℝ)) ∧
      (∑ k ∈ S, (1 + oscillation p x k)^3) / mt p ≤ 2*p.sc.Creg ∧
      diameterOn p x A ≤ s0 p/8} := by
  have hm : MeasurableSet {x : RowPath p |
      ∀ k ∈ S, oscillation p x k ≤ D p ^ (1/12 : ℝ)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_oscillation p k) measurable_const
  have hsum : Measurable (fun x : RowPath p =>
      (∑ k ∈ S, (1 + oscillation p x k)^3) / (mt p : ℝ)) := by
    apply Measurable.div_const
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_const.add (measurable_oscillation p k)).pow_const 3
  exact hm.inter ((measurableSet_le hsum measurable_const).inter
    (measurableSet_le (measurable_diameterOn p hA) measurable_const))

theorem measurableSet_halfMinus (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfMinus p z.1 z.2} := by
  have hstart := measurableSet_eq_fun
    ((ContinuousMap.measurable_eval zeroTime).comp
      (measurable_snd : Measurable (Prod.snd : Torus (side p) × RowPath p → _)))
    measurable_fst
  have hbound := (measurableSet_liftBound p {s | s.val ≤ 1/2} zeroTime 20).preimage
    (measurable_snd : Measurable (Prod.snd : Torus (side p) × RowPath p → _))
  have hmesh := (measurableSet_meshTests p (Finset.range (mt p))
    (A := firstWindow p) (isClosed_le continuous_subtype_val continuous_const).isCompact).preimage
    (measurable_snd : Measurable (Prod.snd : Torus (side p) × RowPath p → _))
  exact hstart.inter (hbound.inter hmesh)

theorem measurableSet_halfPlus (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfPlus p z.1 z.2} := by
  have hend := measurableSet_eq_fun
    ((ContinuousMap.measurable_eval oneTime).comp
      (measurable_snd : Measurable (Prod.snd : Torus (side p) × RowPath p → _)))
    measurable_fst
  have hbound := (measurableSet_liftBound p {s | 1/2 ≤ s.val} oneTime 20).preimage
    (measurable_snd : Measurable (Prod.snd : Torus (side p) × RowPath p → _))
  have hmesh := (measurableSet_meshTests p (Finset.Ico (mt p) (2*mt p))
    (A := lastWindow p) (isClosed_le continuous_const continuous_subtype_val).isCompact).preimage
    (measurable_snd : Measurable (Prod.snd : Torus (side p) × RowPath p → _))
  exact hend.inter (hbound.inter hmesh)

end SFLean.Full.W.LTX012
