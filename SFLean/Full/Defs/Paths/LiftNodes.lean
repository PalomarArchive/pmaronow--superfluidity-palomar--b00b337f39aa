module

public import SFLean.Full.Defs.Paths.BridgeNodes
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

@[expose] public section

/-! Two-stage split of measurable lifted displacement: finite Borel sums and
eventual stabilization, followed by a proved pointwise-limit assembly.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace SFLean.Full.Defs.Paths

def dyadicDisplacement (L : Length) (m : ℕ) (x : C(Time, Torus L)) : R3 :=
  WithLp.toLp 2 (fun c => ∑ k ∈ Finset.range (2^m),
    (QuotientAddGroup.equivIcoMod L.property (-(L.val/2))
      (x (meshTime m (k+1)) c - x (meshTime m k) c)).val)
def DyadicDisplacementMeasurableStatement : Prop :=
  ∀ (L : Length) (m : ℕ), Measurable (dyadicDisplacement L m)
def LiftDyadicStabilizationStatement : Prop :=
  ∀ (L : Length) (x : C(Time, Torus L)) (z : C(Time, R3)), isLift L x z →
    ∀ᶠ m in atTop, dyadicDisplacement L m x = z oneTime - z zeroTime

theorem lift_exists : LiftExistsStatement := by
  intro L x
  let : Fact (0 < L.val) := ⟨L.property⟩
  have hex (c : Fin 3) : ∃ z : C(Time, ℝ),
      (fun t => (z t : AddCircle L.val)) = fun t => x t c := by
    let γ : C(Time, AddCircle L.val) := ⟨fun t => x t c, by fun_prop⟩
    let e : ℝ := ((AddCircle.equivIco L.val 0) (γ 0)).val
    have he : γ 0 = (e : AddCircle L.val) := AddCircle.coe_equivIco.symm
    obtain ⟨z, hz, _⟩ := (AddCircle.isCoveringMap_coe L.val).exists_path_lifts γ e he
    exact ⟨z, hz⟩
  choose z hz using hex
  exact ⟨⟨fun t => WithLp.toLp 2 (fun c => z c t), by fun_prop⟩,
    fun t c => congrFun (hz c) t⟩

/-- Every continuous lift gives the same displacement, with no measure exception. -/
theorem lift_displacement_unique : LiftDisplacementUniqueStatement := by
  intro L x z z' hz hz'
  let : Fact (0 < L.val) := ⟨L.property⟩
  ext c
  have hc (t : Time) : ((z t c - z' t c : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub, hz t c, hz' t c, sub_self]
  have hh := (AddCircle.isCoveringMap_coe L.val).const_of_comp
    (show Continuous (fun t : Time => z t c - z' t c) by fun_prop)
    (fun s t => (hc s).trans (hc t).symm) zeroTime oneTime
  change z oneTime c - z zeroTime c = z' oneTime c - z' zeroTime c
  linarith

theorem displacement_eq_of_lift (L : Length) (x : C(Time, Torus L))
    (z : C(Time, R3)) (hz : isLift L x z) : displacement L x = z oneTime - z zeroTime := by
  exact lift_displacement_unique L x (liftedPath L x) z (Classical.epsilon_spec ⟨z, hz⟩) hz

theorem assemble_displacement_measurable (hfinite : DyadicDisplacementMeasurableStatement)
    (hstabilize : LiftDyadicStabilizationStatement) : LiftDisplacementMeasurableStatement := by
  intro L
  apply measurable_of_tendsto_metrizable (hfinite L)
  apply tendsto_pi_nhds.mpr
  intro x
  obtain ⟨z, hz⟩ := lift_exists L x
  have he := hstabilize L x z hz
  have he' : (fun m => dyadicDisplacement L m x) =ᶠ[atTop] fun _ => displacement L x := by
    filter_upwards [he] with m hm
    exact hm.trans (displacement_eq_of_lift L x z hz).symm
  exact tendsto_const_nhds.congr' he'.symm

end SFLean.Full.Defs.Paths
