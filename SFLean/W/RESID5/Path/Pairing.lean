module

public import SFLean.Full.Contrib.RESID5.PathKernel
public import SFLean.W.RESID5.Path.Restriction
public import SFLean.W.RESID5.Path.Support
public import SFLean.W.THW018.TorusBasic

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID5.Path
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Contrib.RESID5.Path SFLean.Full.Thermal.Energy

theorem TorusPathPairingStatement_of_kernel
    (hkernel : TorusKilledKernelDictionaryStatement) :
    SFLean.Full.Contrib.RESID4.TorusPathPairingStatement := by
  intro q J W hW f g hi
  let μ := configLaw (energy q).geometry J
  let ν := (labelledGeometry q J).law
  let A := Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J)
  let P := OAI.HardSphere.project J (SUPT.length q)
  let S := P ⁻¹' A
  let E := S ×ˢ S
  let : IsFiniteMeasure μ := THW018.torusConfig_finite (SUPT.length q) J
  have hA : MeasurableSet A := labelledAllowed_measurable q J
  have hP : MeasurePreserving P (μ.restrict S) (ν.restrict A) :=
    (THW003.project_preserving J (SUPT.length q)).restrict_preimage hA
  have hE : MeasurableSet E := (hA.preimage hP.measurable).prod (hA.preimage hP.measurable)
  have hp := hP.prod hP
  let F := fun XY : Defs.Paths.Configuration J (SUPT.length q) ×
      Defs.Paths.Configuration J (SUPT.length q) =>
        star (labelledRestriction q J g XY.1) *
        ((SUPT.colorPathKernel (SUPT.length q) (labelledGeometry q J) (uncoloured J)
          (labelledPotential q J W) (halfTime q) XY.1 XY.2).toReal : ℂ) *
        labelledRestriction q J f XY.2
  let G := fun XY : Config J × Config J =>
    star (g XY.1) * labelledKernel q J W XY.1 XY.2 * f XY.2
  have hg : ∀ᵐ X ∂μ.restrict S, labelledRestriction q J g (P X) = g X := by
    filter_upwards [hP.quasiMeasurePreserving.ae (labelledRestriction_coe q J g),
      (THW003.representative_project_ae J (SUPT.length q)).filter_mono
        (ae_mono Measure.restrict_le_self)] with X h₁ h₂
    exact h₁.trans (congrArg g h₂)
  have hf : ∀ᵐ X ∂μ.restrict S, labelledRestriction q J f (P X) = f X := by
    filter_upwards [hP.quasiMeasurePreserving.ae (labelledRestriction_coe q J f),
      (THW003.representative_project_ae J (SUPT.length q)).filter_mono
        (ae_mono Measure.restrict_le_self)] with X h₁ h₂
    exact h₁.trans (congrArg f h₂)
  have hmask : G =ᵐ[μ.prod μ] E.indicator G := by
    filter_upwards [] with XY
    by_cases hxy : XY ∈ E
    · simp [hxy]
    · have hh : ¬ (P XY.1 ∈ A ∧ P XY.2 ∈ A) := hxy
      have hz := labelledKernel_zero_of_endpoint q J W XY.1 XY.2 (not_and_or.mp hh)
      simp [hxy, G, hz]
  have hcomp : G =ᵐ[(μ.prod μ).restrict E] fun XY => F (Prod.map P P XY) := by
    have hg' := (Measure.quasiMeasurePreserving_fst (μ := μ.restrict S)
      (ν := μ.restrict S)).ae hg
    have hf' := (Measure.quasiMeasurePreserving_snd (μ := μ.restrict S)
      (ν := μ.restrict S)).ae hf
    rw [Measure.prod_restrict] at hg' hf'
    filter_upwards [hg', hf', (hkernel q J W hW).filter_mono
      (ae_mono Measure.restrict_le_self), ae_restrict_mem hE] with XY hgxy hfxy hk hxy
    have hh : P XY.1 ∈ A ∧ P XY.2 ∈ A := hxy
    change OAI.HardSphere.project J (SUPT.length q) XY.1 ∈
      Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J) ∧
      OAI.HardSphere.project J (SUPT.length q) XY.2 ∈
      Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J) at hh
    have hk := hk hh
    change star (g XY.1) * labelledKernel q J W XY.1 XY.2 * f XY.2 =
      star (labelledRestriction q J g (P XY.1)) *
        ((SUPT.colorPathKernel (SUPT.length q) (labelledGeometry q J) (uncoloured J)
          (labelledPotential q J W) (halfTime q) (P XY.1) (P XY.2)).toReal : ℂ) *
        labelledRestriction q J f (P XY.2)
    rw [hgxy, hfxy, hk]
  change (∫ XY, G XY ∂μ.prod μ) = ∫ XY, F XY ∂(ν.restrict A).prod (ν.restrict A)
  calc
    _ = ∫ XY, E.indicator G XY ∂μ.prod μ := integral_congr_ae hmask
    _ = ∫ XY, G XY ∂(μ.prod μ).restrict E := integral_indicator hE
    _ = ∫ XY, F (Prod.map P P XY) ∂(μ.prod μ).restrict E := integral_congr_ae hcomp
    _ = _ := by
      have hint : (∫ XY, F XY ∂(ν.restrict A).prod (ν.restrict A)) =
          ∫ XY, F (Prod.map P P XY) ∂(μ.restrict S).prod (μ.restrict S) := by
        rw [← hp.map_eq]
        exact integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
      rw [Measure.prod_restrict (μ := μ) (ν := μ)] at hint
      exact hint.symm

end SFLean.Full.W.RESID5.Path
