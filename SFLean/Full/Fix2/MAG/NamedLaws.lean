module

public import SFLean.Full.Fix2.MAG.ContainerNodes
public import SFLean.W.PATH013.Domains
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

/-! The physical and cell restrictions agree under the injective translated chart. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Fix2.MAG
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem representative_project_of_fundamental {N : ℕ} {M : Length} {X : Paths.Start N}
    (hX : X ∈ Paths.fundamentalCube N M) :
    Paths.representative N M (Paths.projectConfiguration N M X) = X := by
  let : Fact (0 < M.val) := ⟨M.property⟩
  funext i
  apply PiLp.ext
  intro c
  exact AddCircle.equivIco_coe_of_mem (by simpa only [zero_add] using hX i c)

theorem projection_injective_fundamental (N : ℕ) (M : Length) :
    Set.InjOn (Paths.projectConfiguration N M) (Paths.fundamentalCube N M) := by
  intro X hX Y hY h
  rw [← representative_project_of_fundamental hX, ← representative_project_of_fundamental hY, h]

theorem translated_measurePreserving (N : ℕ) (offset : R3) :
    MeasurePreserving (translatedStart (N := N) offset)
      (Paths.configurationLebesgue N) (Paths.configurationLebesgue N) := by
  unfold Paths.configurationLebesgue translatedStart Paths.euclideanLebesgue
  refine measurePreserving_pi _ _ (f := fun _ (x : R3) => x + offset) ?_
  intro i
  exact measurePreserving_add_right _ offset

theorem translated_restrict_map (N : ℕ) (offset : R3) (A : Set (Paths.Start N)) :
    ((Paths.configurationLebesgue N).restrict A).map (translatedStart offset) =
      (Paths.configurationLebesgue N).restrict (translatedStart offset '' A) := by
  let e : Paths.Start N ≃ᵐ Paths.Start N := MeasurableEquiv.addRight (fun _ => offset)
  have hp := translated_measurePreserving N offset
  have h := e.restrict_map (Paths.configurationLebesgue N) (e '' A)
  rw [Set.preimage_image_eq _ e.injective] at h
  change ((Paths.configurationLebesgue N).map (translatedStart offset)).restrict
      (translatedStart offset '' A) = _ at h
  rw [hp.map_eq] at h
  exact h.symm

theorem containerNamedLawsV2 : N19ContainerNamedLawsStatementV2 := by
  intro hlaw g hg M offset center field mode b R p hp he
  let A := Paths.containerAllowed g.N g.L g.exclusion g.shape
  let B := translatedStart offset '' A
  let q := Paths.projectConfiguration g.N M
  have hB : B ⊆ Paths.fundamentalCube g.N M := by
    intro X hX
    have hi := he (subset_closure hX)
    exact fun i c => Ioo_subset_Ico_self (hi i c)
  have hpre : q ⁻¹' translatedDomain g M offset ∩ Paths.fundamentalCube g.N M = B := by
    apply Subset.antisymm
    · rintro X ⟨⟨Y, hY, hq⟩, hX⟩
      have hXY := projection_injective_fundamental g.N M (hB hY) hX hq
      exact hXY ▸ hY
    · intro X hX
      exact ⟨⟨X, hX, rfl⟩, hB hX⟩
  have hq : Measurable q := by
    unfold q Paths.projectConfiguration Paths.project
    fun_prop
  have htorus : Operators.torusLaw g.N M =
      ((Paths.configurationLebesgue g.N).restrict (Paths.fundamentalCube g.N M)).map q :=
    (hlaw.1 g.N M).symm
  have hdom : MeasurableSet (translatedDomain g M offset) := hp.2.1.measurableSet
  change (((Paths.configurationLebesgue g.N).restrict A).map
    (q ∘ translatedStart offset)) =
      (Operators.torusLaw g.N M).restrict (translatedDomain g M offset)
  rw [← Measure.map_map hq (translated_measurePreserving g.N offset).measurable,
    translated_restrict_map, htorus, Measure.restrict_map hq hdom,
    Measure.restrict_restrict (hdom.preimage hq), hpre]

end SFLean.Full.Fix2.MAG
