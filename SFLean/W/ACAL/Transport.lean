module

public import SFLean.W.ACAL.Dict
public import SFLean.Full.Contrib.ACAL.Close

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.ACAL
open SFLean.Full.Contrib.ACAL
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem low_preimage (hcell : CellDictionaryStatement)
    (s : SpatialData) (q : SFLean.Full.Contrib.SUPT.Job) (hK : 100 ≤ q.K.val)
    (A : Finset (Fin 3 → Fin q.K.val)) :
    projectConfiguration q ⁻¹' {X | ∀ v ∈ A, SFLean.Full.Contrib.SUPT.low s q v X} =
      lowEvent (energyParameters q) s.ell (sites q A) := by
  ext X
  constructor
  · intro h v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    change (cellCount _ _ _ X : ℝ) < _
    erw [hcell q hK w X]
    exact h w hw
  · intro h v hv
    have hv' : site v ∈ sites q A := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    change (_ : ℝ) < _
    erw [← hcell q hK v X]
    exact h (site v) hv'

theorem close_preimage (hclose : CloseDictionaryStatement)
    (s : SpatialData) (q : SFLean.Full.Contrib.SUPT.Job)
    (A : Finset (Fin 3 → Fin q.K.val)) :
    projectConfiguration q ⁻¹' {X | ∀ v ∈ A, SFLean.Full.Contrib.SUPT.close s q v X} =
      closeEvent (energyParameters q) s.theta s.b (sites q A) := by
  ext X
  constructor
  · intro h v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    change _ ≤ (closeCount _ _ _ X : ℝ)
    erw [hclose s q w X]
    exact h w hw
  · intro h v hv
    have hv' : site v ∈ sites q A := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    change _ ≤ (_ : ℝ)
    erw [← hclose s q v X]
    exact h (site v) hv'

theorem tails_transport (hcell : CellDictionaryStatement)
    (hmeas : SpatialEventMeasurabilityStatement)
    (s : SpatialData) (q : SFLean.Full.Contrib.SUPT.Job) (hK : 100 ≤ q.K.val)
    (d : ThermalData (energyParameters q).geometry)
    (hlaw : (equilibriumLaw (energyParameters q) d).map (projectConfiguration q) =
      SFLean.Full.Contrib.SUPT.equilibrium q)
    (A : Finset (Fin 3 → Fin q.K.val)) (c₁ c₂ : ℝ)
    (hlow : lowTail (energyParameters q) d s.ell c₁ (sites q A))
    (hclose : closeTail (energyParameters q) d s.theta s.b c₂ (sites q A)) :
    SFLean.Full.Contrib.SUPT.equilibrium q {X | ∀ v ∈ A, SFLean.Full.Contrib.SUPT.low s q v X} ≤
      ENNReal.ofReal (Real.exp (-c₁*SFLean.Full.Contrib.SUPT.density q*A.card)) ∧
    SFLean.Full.Contrib.SUPT.equilibrium q {X | ∀ v ∈ A, SFLean.Full.Contrib.SUPT.close s q v X} ≤
      ENNReal.ofReal (Real.exp (-c₂*s.theta*s.b*
        SFLean.Full.Contrib.SUPT.density q^(2/3:ℝ)*A.card)) := by
  dsimp only [energyParameters] at hlaw hlow hclose ⊢
  rw [← hlaw]
  erw [Measure.map_apply (projectConfiguration_measurable q) (hmeas s q A).1,
    Measure.map_apply (projectConfiguration_measurable q) (hmeas s q A).2,
    low_preimage hcell s q hK A, close_preimage CloseDictionaryStatement_holds s q A]
  simpa only [lowTail, closeTail, sites_card, energyParameters, density, size,
    SFLean.Full.Contrib.SUPT.density, SFLean.Full.Contrib.SUPT.length, integerLength,
    Real.rpow_eq_pow] using And.intro hlow hclose

theorem lowTail_weaken (p : Parameters) (d : ThermalData p.geometry) (ell c c' : ℝ)
    (A : Finset Site) (hD : 0 ≤ density p) (hc : c ≤ c') (h : lowTail p d ell c' A) :
    lowTail p d ell c A := by
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hD (Nat.cast_nonneg A.card))]

theorem closeTail_weaken (p : Parameters) (d : ThermalData p.geometry) (theta b c c' : ℝ)
    (A : Finset Site) (htheta : 0 ≤ theta) (hb : 0 ≤ b) (hD : 0 ≤ density p)
    (hc : c ≤ c') (h : closeTail p d theta b c' A) : closeTail p d theta b c A := by
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hp : 0 ≤ theta*b*Real.rpow (density p) (2/3:ℝ)*(A.card : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg htheta hb) (Real.rpow_nonneg hD _)) (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hc hp]

end SFLean.Full.W.ACAL
