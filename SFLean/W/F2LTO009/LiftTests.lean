module

public import SFLean.Full.Fix2.LTOR.SamplingNodes
public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators Classical

namespace SFLean.Full.W.F2LTO009
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def projectCurve (L : Length) (z : C(Time, R3)) : C(Time, Torus L) :=
  ⟨fun t => project L (z t), by unfold project; fun_prop⟩

theorem continuous_projectCurve (L : Length) : Continuous (projectCurve L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => project L (z.1 z.2))
  unfold project
  fun_prop

theorem surjective_projectCurve (L : Length) : Function.Surjective (projectCurve L) := by
  intro x
  obtain ⟨z, hz⟩ := lift_exists L x
  refine ⟨z, ?_⟩
  ext t c
  exact hz t c

theorem lift_difference (L : Length) (x : C(Time, Torus L))
    (z z' : C(Time, R3)) (hz : isLift L x z) (hz' : isLift L x z') (u v : Time) :
    z u - z v = z' u - z' v := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  ext c
  have hc (t : Time) : ((z t c - z' t c : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub, hz t c, hz' t c, sub_self]
  have hh := (AddCircle.isCoveringMap_coe L.val).const_of_comp
    (show Continuous (fun t : Time => z t c - z' t c) by fun_prop)
    (fun s t => (hc s).trans (hc t).symm) u v
  change z u c - z v c = z' u c - z' v c
  linarith

def liftDiameter (z : C(Time, R3)) (A : Set Time) : ℝ :=
  sSup {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖z u - z v‖}

theorem continuous_liftDiameter (A : Set Time) (hA : IsClosed A) :
    Continuous (fun z : C(Time, R3) => liftDiameter z A) := by
  have he (z : C(Time, R3)) : {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖z u - z v‖} =
      (fun uv : Time × Time => ‖z uv.1 - z uv.2‖) '' (A ×ˢ A) := by
    ext d
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact ⟨u, hu, v, hv, rfl⟩
  unfold liftDiameter
  simp_rw [he]
  exact (hA.isCompact.prod hA.isCompact).continuous_sSup (by fun_prop)

theorem diameterOn_of_lift (p : SlabParams) (x : RowPath p) (z : C(Time, R3))
    (hz : isLift (side p) x z) (A : Set Time) :
    diameterOn p x A = liftDiameter z A := by
  have hl : isLift (side p) x (lift p x) := Classical.epsilon_spec ⟨z, hz⟩
  unfold diameterOn liftDiameter
  congr 1
  ext d
  simp_rw [lift_difference (side p) x (lift p x) z hl hz]

theorem measurable_diameterOn (p : SlabParams) (A : Set Time) (hA : IsClosed A) :
    Measurable (fun x : RowPath p => diameterOn p x A) := by
  apply ((continuous_projectCurve (side p)).measurable.measurable_comp_iff_of_surjective
    (surjective_projectCurve (side p))).mp
  have he : (fun x : RowPath p => diameterOn p x A) ∘ projectCurve (side p) =
      fun z => liftDiameter z A := by
    funext z
    exact diameterOn_of_lift p _ z (fun _ _ => rfl) A
  rw [he]
  exact (continuous_liftDiameter A hA).measurable

theorem measurable_oscillation (p : SlabParams) (k : ℕ) :
    Measurable (fun x : RowPath p => oscillation p x k) := by
  apply (measurable_diameterOn p (meshWindow p k) ?_).div_const
  exact (isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const)

theorem measurableSet_regular (p : SlabParams) : MeasurableSet {x | regular p x} := by
  have hm : MeasurableSet {x : RowPath p | ∀ k ∈ Finset.range (2*mt p),
      oscillation p x k ≤ D p ^ (1/12 : ℝ)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_oscillation p k) measurable_const
  have ha : MeasurableSet {x : RowPath p |
      (∑ k ∈ Finset.range (2*mt p), (1+oscillation p x k)^3)/(2*mt p) ≤ p.sc.Creg} := by
    apply measurableSet_le _ measurable_const
    apply Measurable.div_const
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_const.add (measurable_oscillation p k)).pow_const 3
  have h0 : MeasurableSet {x : RowPath p | diameterOn p x (firstWindow p) ≤ s0 p/8} :=
    measurableSet_le (measurable_diameterOn p _
      (isClosed_le continuous_subtype_val continuous_const)) measurable_const
  have h1 : MeasurableSet {x : RowPath p | diameterOn p x (lastWindow p) ≤ s0 p/8} :=
    measurableSet_le (measurable_diameterOn p _
      (isClosed_le continuous_const continuous_subtype_val)) measurable_const
  exact hm.inter (ha.inter (h0.inter h1))

theorem lift_lattice_shift (L : Length) (x : C(Time, Torus L))
    (z z' : C(Time, R3)) (hz : isLift L x z) (hz' : isLift L x z') :
    ∃ k : Fin 3 → ℤ, ∀ t, z' t = z t + L.val • integerVector k := by
  have hc (c : Fin 3) : ∃ k : ℤ, (k : ℝ)*L.val = z' zeroTime c - z zeroTime c := by
    have he : ((z' zeroTime c - z zeroTime c : ℝ) : AddCircle L.val) = 0 := by
      rw [AddCircle.coe_sub, hz zeroTime c, hz' zeroTime c, sub_self]
    simpa only [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff L.val).mp he
  choose k hk using hc
  have hzero : z' zeroTime = z zeroTime + L.val • integerVector k := by
    ext c
    change z' zeroTime c = z zeroTime c + L.val * (k c : ℝ)
    linarith [hk c]
  refine ⟨k, fun t => ?_⟩
  have ht := lift_difference L x z' z hz' hz t zeroTime
  calc
    z' t = (z' t - z' zeroTime) + z' zeroTime := by abel
    _ = z t + L.val • integerVector k := by rw [ht, hzero]; abel

theorem confined_projectCurve_iff (p : SlabParams) (v : Cell p) (z : C(Time, R3)) :
    confined p v (projectCurve (side p) z) ↔
      ∃ k : Fin 3 → ℤ, ∀ t, ‖z t + (side p).val • integerVector k - cellCenter p v‖ ≤ 10 := by
  constructor
  · rintro ⟨z', hz', hb⟩
    obtain ⟨k, hk⟩ := lift_lattice_shift (side p) _ z z' (fun _ _ => rfl) hz'
    exact ⟨k, fun t => by rw [← hk t]; exact hb t⟩
  · rintro ⟨k, hk⟩
    let z' : C(Time, R3) := ⟨fun t => z t + (side p).val • integerVector k, by fun_prop⟩
    refine ⟨z', ?_, hk⟩
    intro t c
    change ((z t c + (side p).val * (k c : ℝ) : ℝ) : AddCircle (side p).val) = _
    rw [AddCircle.coe_add, show (((side p).val * (k c : ℝ) : ℝ) :
        AddCircle (side p).val) = 0 from
      (AddCircle.coe_eq_zero_iff (side p).val).mpr ⟨k c, by simp [zsmul_eq_mul, mul_comm]⟩,
      add_zero]
    rfl

theorem measurableSet_confined (p : SlabParams) (v : Cell p) :
    MeasurableSet {x | confined p v x} := by
  apply ((continuous_projectCurve (side p)).measurable.measurableSet_preimage_iff_of_surjective
    (surjective_projectCurve (side p))).mp
  have he : projectCurve (side p) ⁻¹' {x | confined p v x} =
      ⋃ k : Fin 3 → ℤ, {z : C(Time, R3) |
        ∀ t, ‖z t + (side p).val • integerVector k - cellCenter p v‖ ≤ 10} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, confined_projectCurve_iff]
  rw [he]
  apply MeasurableSet.iUnion
  intro k
  apply IsClosed.measurableSet
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun t => isClosed_le (by fun_prop) continuous_const

end SFLean.Full.W.F2LTO009
