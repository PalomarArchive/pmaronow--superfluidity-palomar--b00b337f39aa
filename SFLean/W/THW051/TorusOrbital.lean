module

public import SFLean.Full.Thermal.Energy.Temperature
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW051

open SFLean.Full.Thermal.Energy

theorem torus_pointLaw_univ (L : OAI.HardSphere.Length) :
    pointLaw (.torus L) univ = ENNReal.ofReal (size (.torus L)) := by
  have hreal : realLaw = (MeasureTheory.volume : Measure ℝ) := rfl
  simp [pointLaw, hreal, Measure.pi_univ, Real.volume_Ico, size,
    ENNReal.ofReal_pow L.property.le]

theorem torus_size_pos (L : OAI.HardSphere.Length) : 0 < size (.torus L) :=
  pow_pos L.property 3

theorem torus_geometry_measure (L : OAI.HardSphere.Length) :
    GeometryMeasureStatement (.torus L) := by
  constructor
  · simp [physicalRegion, torus_pointLaw_univ]
  · simp [regionSize, physicalRegion, torus_pointLaw_univ,
      ENNReal.toReal_ofReal (torus_size_pos L).le]

theorem geometry_measure_of_valid (g : Geometry) (hg : geometryValid g) :
    GeometryMeasureStatement g := by
  cases g with
  | torus L => exact torus_geometry_measure L
  | container U =>
    exact ⟨hg.1.2.2.2.2, by simp [regionSize, pointLaw, physicalRegion, size]⟩

def torusOrbital (L : OAI.HardSphere.Length) : Orbital where
  value := fun _ => (Real.sqrt (size (.torus L)))⁻¹
  bound := (size (.torus L))⁻¹
  cost := 0

theorem torusOrbital_square (L : OAI.HardSphere.Length) (x : Point) :
    (torusOrbital L).value x ^ 2 = (size (.torus L))⁻¹ := by
  change (Real.sqrt (size (.torus L)))⁻¹ ^ 2 = (size (.torus L))⁻¹
  rw [inv_pow, Real.sq_sqrt (torus_size_pos L).le]

theorem torusOrbital_gradient (L : OAI.HardSphere.Length) (x : Point) :
    orbitalGradient (torusOrbital L) x = 0 := by
  simp [orbitalGradient, torusOrbital]

theorem torusOrbital_valid (L : OAI.HardSphere.Length) :
    orbitalValid (.torus L) (torusOrbital L) := by
  have hV := torus_size_pos L
  let : IsFiniteMeasure (pointLaw (.torus L)) :=
    ⟨by rw [torus_pointLaw_univ]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨contDiff_const, ?_, ?_, ?_, inv_nonneg.mpr hV.le, ?_, ?_, ?_⟩
  · intro z x
    rfl
  · simpa only [torusOrbital_square] using
      (integrable_const ((size (.torus L))⁻¹) :
        Integrable (fun _ : Point => (size (.torus L))⁻¹) (pointLaw (.torus L)))
  · simp [torusOrbital_square, integral_const, measureReal_def, torus_pointLaw_univ,
      ENNReal.toReal_ofReal hV.le, smul_eq_mul, ne_of_gt hV]
  · intro x
    exact (torusOrbital_square L x).le
  · rw [show orbitalGradient (torusOrbital L) = fun _ => 0 from
      funext (torusOrbital_gradient L)]
    exact integrable_zero _ _ _
  · change (∫ x, orbitalGradient (torusOrbital L) x ∂pointLaw (.torus L)) ≤ 0
    simp only [torusOrbital_gradient, integral_zero, le_refl]

theorem TorusOrbitalSupplyStatement_holds :
    SFLean.Full.Thermal.Energy.TorusOrbitalSupplyStatement := by
  intro p _ L hL
  refine ⟨torusOrbital L, ?_, ?_, ?_⟩
  · rw [hL]
    exact torusOrbital_valid L
  · rw [hL]
    change (size (.torus L))⁻¹ ≤ 2 / size (.torus L)
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (torus_size_pos L).le
  · norm_num [torusOrbital]

end SFLean.Full.W.THW051
