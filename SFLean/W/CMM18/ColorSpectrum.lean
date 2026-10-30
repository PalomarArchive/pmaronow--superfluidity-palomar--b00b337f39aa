module

public import SFLean.W.CMM18.Forms
public import SFLean.W.AMM18.ColorSpectrum
public import SFLean.Full.Contrib.CMM.OperatorLeaves

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.CMM18
open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND
open SFLean.Full.Contrib.CMM
open SFLean.Full.W.SDX004

def colorProjection (a : Application) :
    ColoredLabelled a.geometry →L[ℂ] ColoredLabelled a.geometry :=
  (colorInclusion a).toContinuousLinearMap.comp (colorInclusion a).toContinuousLinearMap.adjoint

theorem colorProjection_eq_average (a : Application)
    (hB : ColorBounds a.geometry) (hperm : PermutationInvariantLaw a.geometry) :
    colorProjection a = groupAverage (coloredAction a.geometry hB hperm) := by
  obtain ⟨hQ, hQQ⟩ := groupAverage_properties (coloredAction a.geometry hB hperm)
    (coloredAction_one _ _ _) (coloredAction_mul _ _ _)
  apply AMM18.projection_eq_of_fixed_range (colorInclusion a) _ hQ hQQ
  have hm (f : ColoredLabelled a.geometry) :
      f ∈ Contrib.AMM.colorSymmetric a ↔
      groupAverage (coloredAction a.geometry hB hperm) f = f := by
    rw [AMM18.colorSymmetric_eq a hB hperm]
    rfl
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact (hm _).mp g.property
  · intro hf
    exact ⟨⟨f, (hm _).mpr hf⟩, rfl⟩

theorem colorProjection_domain (a : Application)
    (hB : ColorBounds a.geometry) (hperm : PermutationInvariantLaw a.geometry)
    (D : SectorData (d := 3) a.geometry) (hD : PathDirichletLinked a D.K)
    {f : ColoredLabelled a.geometry}
    (hf : f ∈ formDomain (SDX035.finiteSumHamiltonian D.K)) :
    colorProjection a f ∈ formDomain (SDX035.finiteSumHamiltonian D.K) := by
  rw [colorProjection_eq_average a hB hperm, groupAverage_apply]
  apply SDX021.formDomain_smul
  exact (SDX021.formSubmodule (SDX035.finiteSumHamiltonian D.K)).sum_mem
    (fun π _ => AMM18.coloredAction_formDomain a hB hperm D hD π hf)

theorem colorProjection_pair (a : Application) (ha : a.Valid)
    (hB : ColorBounds a.geometry) (hperm : PermutationInvariantLaw a.geometry)
    (D : SectorData (d := 3) a.geometry) (hD : PathDirichletLinked a D.K)
    {f g : ColoredLabelled a.geometry}
    (hf : f ∈ formDomain (SDX035.finiteSumHamiltonian D.K))
    (hg : g ∈ formDomain (SDX035.finiteSumHamiltonian D.K)) :
    formPair (SDX035.finiteSumHamiltonian D.K) (colorProjection a f) g =
      formPair (SDX035.finiteSumHamiltonian D.K) f (colorProjection a g) := by
  simp only [colorProjection_eq_average a hB hperm]
  apply AMM18.average_formPair (SDX035.finiteSumHamiltonian D.K)
    (SDX035.finiteSumHamiltonian_heatRegular D.K hD.1)
    (coloredAction a.geometry hB hperm)
    (coloredAction_one _ _ _) (coloredAction_mul _ _ _) _ _ hf hg
  · intro π u hu
    exact AMM18.coloredAction_formDomain a hB hperm D hD π hu
  · intro π u v hu hv
    exact coloredAction_formPair a ha hB hperm D hD π hu hv

theorem ColorSpectrumStatement_holds : Contrib.CMM.ColorSpectrumStatement := by
  intro a ha D hD
  let hB := AMM18.geometry_colorBounds a ha
  let hperm := AMM18.geometry_permutationInvariant a
  have hL := SDX035.finiteSumHamiltonian_heatRegular D.K hD.1
  have hP : FormProjectionCommutation (SDX035.finiteSumHamiltonian D.K)
      (colorProjection a) :=
    ⟨AMM18.inclusion_projection_symmetric (colorInclusion a),
      AMM18.inclusion_projection_idempotent (colorInclusion a),
      fun _ hf => colorProjection_domain a hB hperm D hD hf,
      fun _ hf _ hg => colorProjection_pair a ha hB hperm D hD hf hg⟩
  obtain ⟨J, hJ, K, hK, hR⟩ := AMM18.reducing_spectrum
    (SDX035.finiteSumHamiltonian D.K) (colorInclusion a) hL hP
  exact ⟨J, hJ, K, hK, hR, hP⟩

end SFLean.Full.W.CMM18
