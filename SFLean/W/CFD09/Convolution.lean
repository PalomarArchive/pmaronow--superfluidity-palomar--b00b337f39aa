module

public import SFLean.W.CFD09.Symmetric
public import SFLean.W.CFD.Basic
public import SFLean.W.AFD09.Convolution

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD09
open SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.CFD

attribute [local irreducible] containerField symmetricContainerField

theorem loopWeight_half_square (q : SFLean.Full.Contrib.SUPC.Job)
    (hq : SFLean.Full.Thermal.Energy.parametersValid (energy q)) (J : ℕ)
    (W : R3 → ℝ) (hW : SFLean.Full.Thermal.Slab.boundedField
      (physical (energy q)).geometry W) (X : SFLean.Full.Thermal.Energy.Config J) :
    loopWeight (energy q) J W (configEquiv J X) =
      ∫⁻ Y, halfWeight (energy q) J W X Y * halfWeight (energy q) J W X Y
        ∂SFLean.Full.Thermal.Energy.configLaw (energy q).geometry J := by
  let U := pointEquiv.symm ⁻¹' (pointEquiv ⁻¹' SFLean.Full.Contrib.SUPC.region q)
  have hU : IsOpen U := hq.1.1.1.preimage (PiLp.continuous_ofLp 2 _)
  let r := SFLean.Full.Thermal.Slab.radius (physical (energy q))
  let β := SFLean.Full.Thermal.Slab.beta (physical (energy q))
  have hβ : 0 < β := inv_pos.mpr q.T.property
  let u : Duration := ⟨β/2, div_pos hβ (by norm_num)⟩
  have hu : (addDuration u u).val = β := by dsimp [addDuration, u]; ring
  have hh (V V' : SFLean.Full.Thermal.Energy.Config J) :
      halfWeight (energy q) J W V V' =
        symmetricContainerField J U r u W (configEquiv J V) (configEquiv J V') := by
    simp only [halfWeight, symmetricContainerField, containerField_eq J U hU]
    rfl
  have hd : loopWeight (energy q) J W (configEquiv J X) =
      symmetricContainerField J U r (addDuration u u) W
        (configEquiv J X) (configEquiv J X) := by
    simp only [loopWeight, symmetricContainerField, containerField_eq J U hU, hu]
    rfl
  have hm := measurable_symmetricContainerField J U hU r u W hW.1 hW.2.1
  have hlaw := SFLean.Full.W.CFD.ConfigurationLawStatement_holds (energy q) J
  calc
    _ = ∫⁻ Y, symmetricContainerField J U r u W (configEquiv J X) Y *
        symmetricContainerField J U r u W (configEquiv J X) Y
        ∂configurationLebesgue J := by
      rw [hd, symmetricContainerField_diagonal J U hU r u W hW.1 hW.2.1]
    _ = ∫⁻ Y, symmetricContainerField J U r u W (configEquiv J X) (configEquiv J Y) *
        symmetricContainerField J U r u W (configEquiv J X) (configEquiv J Y)
        ∂SFLean.Full.Thermal.Energy.configLaw (energy q).geometry J :=
      (hlaw.lintegral_comp (hm.of_uncurry_left.mul hm.of_uncurry_left)).symm
    _ = _ := by simp only [← hh]

theorem FieldConvolutionStatement_holds :
    SFLean.Full.Contrib.CFD.FieldConvolutionStatement := by
  intro _hFK q hq J _hJ _hJN W hW R hR
  filter_upwards [hR] with X hX
  rw [loopWeight_half_square q hq J W hW X]
  exact SFLean.Full.W.AFD09.represented_row_square _ _ (R X) hX

end SFLean.Full.W.CFD09
