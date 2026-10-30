module

public import SFLean.W.CCAL.Model

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.CCAL
open SFLean.Full.Contrib.CCAL
open SFLean.Full.Contrib
open SFLean.Full.Challenge.V2.Stiffness
open Paths
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem floor_half_cell (x : ℝ) (z : ℤ) :
    ⌊x+1/2⌋ = z ↔ x-(z : ℝ) ∈ Ico (-1/2 : ℝ) (1/2) := by
  rw [Int.floor_eq_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem CellDictionaryStatement_holds : CCAL.CellDictionaryStatement := by
  intro q v X
  unfold cellCount containerStarts
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (fun c => ⌊X i c+1/2⌋) = v ↔ ∀ c, X i c-(v c : ℝ) ∈ Ico (-1/2 : ℝ) (1/2)
  rw [funext_iff]
  exact forall_congr' fun c => floor_half_cell (X i c) (v c)

theorem distance_point (U : Set Point) (x y : Point) :
    distance (.container U) x y = dist (pointEquiv x) (pointEquiv y) := by
  simp only [distance, EuclideanSpace.dist_eq, pointEquiv,
    PiLp.coe_symm_continuousLinearEquiv, Real.dist_eq, sq_abs]

theorem close_scale (s : SpatialData) (q : SUPC.Job) (hq : SUPC.ShapeRange q) :
    scale (energyParameters q) s.b = Thermal.closeScale (SUPC.params s q 0) := by
  simp only [scale, Thermal.closeScale, SUPC.params, localParameters,
    energy_density q hq, Real.rpow_eq_pow, neg_div]

theorem CloseDictionaryStatement_holds : CCAL.CloseDictionaryStatement := by
  intro s q hq v X
  unfold closeCount containerClose
  rw [close_scale s q hq]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [energyParameters, distance_point]
  rfl

theorem SpatialEventMeasurabilityStatement_holds : CCAL.SpatialEventMeasurabilityStatement := by
  intro s q A
  constructor
  · simp only [SUPC.low, ofPred_forall]
    exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
      measurableSet_lt (SUPC.starts_measurable q v) measurable_const
  · simp only [SUPC.close, ofPred_forall]
    exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (SUPC.close_measurable q _ v)

theorem low_preimage (s : SpatialData) (q : SUPC.Job) (hq : SUPC.ShapeRange q) (A : Finset Site) :
    configurationEquiv q.N ⁻¹' {X | ∀ v ∈ A, SUPC.low s q v X} =
      lowEvent (energyParameters q) s.ell A := by
  ext X
  change (∀ v ∈ A, SUPC.low s q v (configurationEquiv q.N X)) ↔
    ∀ v ∈ A, (cellCount (energyParameters q).geometry Finset.univ v X : ℝ) <
      s.ell*density (energyParameters q)
  simp only [SUPC.low, energy_density q hq, CellDictionaryStatement_holds q]

theorem close_preimage (s : SpatialData) (q : SUPC.Job) (hq : SUPC.ShapeRange q) (A : Finset Site) :
    configurationEquiv q.N ⁻¹' {X | ∀ v ∈ A, SUPC.close s q v X} =
      closeEvent (energyParameters q) s.theta s.b A := by
  ext X
  change (∀ v ∈ A, SUPC.close s q v (configurationEquiv q.N X)) ↔
    ∀ v ∈ A, s.theta*density (energyParameters q) ≤
      (closeCount (energyParameters q).geometry v (scale (energyParameters q) s.b) X : ℝ)
  simp only [SUPC.close, energy_density q hq, CloseDictionaryStatement_holds s q hq]

theorem tails_transport (s : SpatialData) (q : SUPC.Job) (hq : SUPC.ShapeRange q)
    (d : ThermalData (energyParameters q).geometry)
    (hlaw : (equilibriumLaw (energyParameters q) d).map (configurationEquiv q.N) = SUPC.equilibrium q)
    (A : Finset Site) (c₁ c₂ : ℝ)
    (hlow : lowTail (energyParameters q) d s.ell c₁ A)
    (hclose : closeTail (energyParameters q) d s.theta s.b c₂ A) :
    SUPC.equilibrium q {X | ∀ v ∈ A, SUPC.low s q v X} ≤
      ENNReal.ofReal (Real.exp (-c₁*SUPC.density q*A.card)) ∧
    SUPC.equilibrium q {X | ∀ v ∈ A, SUPC.close s q v X} ≤
      ENNReal.ofReal (Real.exp (-c₂*s.theta*s.b*SUPC.density q^(2/3:ℝ)*A.card)) := by
  change (equilibriumLaw (energyParameters q) d) (lowEvent (energyParameters q) s.ell A) ≤ _ at hlow
  change (equilibriumLaw (energyParameters q) d) (closeEvent (energyParameters q) s.theta s.b A) ≤ _ at hclose
  rw [energy_density q hq] at hlow hclose
  dsimp only [energyParameters] at hlaw hlow hclose ⊢
  rw [← hlaw]
  erw [Measure.map_apply (configurationEquiv q.N).measurable
      (SpatialEventMeasurabilityStatement_holds s q A).1,
    Measure.map_apply (configurationEquiv q.N).measurable
      (SpatialEventMeasurabilityStatement_holds s q A).2,
    low_preimage s q hq A, close_preimage s q hq A]
  exact ⟨hlow, hclose⟩

end SFLean.Full.W.CCAL
