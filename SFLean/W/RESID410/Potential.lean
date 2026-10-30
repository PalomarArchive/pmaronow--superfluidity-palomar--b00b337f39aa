module

public import SFLean.Full.Contrib.RESID410.Transport
public import SFLean.W.RESID410.Support
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID410
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Contrib.RESID410
open SFLean.Full.Thermal.Energy

theorem LabelledPotentialTransportStatement_holds : LabelledPotentialTransportStatement := by
  intro q hp J W hW v u hv hu
  let A := Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J)
  let B := allowed (energy q).geometry (radius (energy q)) J univ
  let R := OAI.HardSphere.representative J (SUPT.length q)
  let F : Config J → ℂ := fun X =>
    -((particleSum (fieldOnCell W) X : ℂ) * star (v.1 X) * u.1 X)
  have hemb : MeasurableEmbedding R := by
    apply (THW003.representative_measurable J (SUPT.length q)).measurableEmbedding
    intro x y hxy
    have h := congrArg (OAI.HardSphere.project J (SUPT.length q)) hxy
    simpa only [OAI.HardSphere.project_representative] using h
  have hA (X : Defs.Paths.Configuration J (SUPT.length q)) : X ∈ A ↔ R X ∈ B := by
    have h := RESID319.labelledAllowed_project q J (R X)
    simpa only [R, OAI.HardSphere.project_representative] using h
  have hpval (X : Defs.Paths.Configuration J (SUPT.length q)) :
      labelledPotential q J W X = -particleSum (fieldOnCell W) (R X) := by
    rfl
  have hs := (THW018.scalarCarrier_subset_physicalScalar (energy q).geometry hp.1
    (radius (energy q)) J false (subset_closure ⟨u, hu, rfl⟩)).1
  have hq :
      (∫ X, star (labelledRestriction q J v.1 X) *
          (labelledPotential q J W X : ℂ) * labelledRestriction q J u.1 X
          ∂(labelledGeometry q J).law.restrict A) =
      ∫ X, F (R X) ∂(labelledGeometry q J).law.restrict A := by
    apply integral_congr_ae
    filter_upwards [restriction_coe_labelled q hp J v hv,
      restriction_coe_labelled q hp J u hu] with X hvX huX
    rw [hvX, huX, hpval]
    simp only [F, Complex.ofReal_neg]
    ring
  rw [hq, ← integral_indicator (labelledAllowed_measurable q J)]
  have hind : A.indicator (fun X => F (R X)) = fun X => B.indicator F (R X) := by
    funext X
    by_cases hX : X ∈ A
    · rw [indicator_of_mem hX, indicator_of_mem ((hA X).mp hX)]
    · rw [indicator_of_notMem hX, indicator_of_notMem (fun h => hX ((hA X).mpr h))]
  rw [hind]
  change (∫ X, B.indicator F (R X) ∂THW003.quotientLaw J (SUPT.length q)) = _
  rw [(THW003.representative_preserving J (SUPT.length q)).integral_comp hemb]
  have hF : B.indicator F =ᵐ[configLaw (energy q).geometry J] F := by
    filter_upwards [hs] with X hX
    by_cases hmem : X ∈ B
    · exact indicator_of_mem hmem _
    · rw [indicator_of_notMem hmem]
      simp [F, hX hmem]
  change (∫ X, B.indicator F X ∂configLaw (energy q).geometry J) = _
  rw [integral_congr_ae hF]
  exact integral_neg _

end SFLean.Full.W.RESID410
