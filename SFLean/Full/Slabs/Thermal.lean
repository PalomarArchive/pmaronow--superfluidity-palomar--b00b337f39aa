module

public import SFLean.Full.Slabs.LawNodes
public import SFLean.Full.Defs.Paths.BridgeNodes

@[expose] public section

/-! Lemma 8.2 (`lem:thermal-slab`), P:3282–3320.
The auxiliary configuration is integrated with the explicit spatial measure.
The common path law retains the full-gas normalizer and all-time killing.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths
variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

/-- Lebesgue-initial Brownian path law, defined by its free bridge mixture. -/
def freePathLaw (G : Gas N X) (δ : Duration) : Measure (SlabPath N X) :=
  G.spatial.bind (fun Y => G.spatial.bind (fun Z => G.bridge δ Y Z))
def thermalWeight (G : Gas N X) (β δ : Duration) (x : SlabPath N X) : ℝ≥0∞ := by
  classical
  exact if x ∈ G.survival then
    (G.Z β)⁻¹ * kernelMass G (complementDuration β δ) (x oneTime, x zeroTime) else 0
def thermalPathLaw (G : Gas N X) (β δ : Duration) : Measure (SlabPath N X) :=
  (freePathLaw G δ).withDensity (thermalWeight G β δ)
def purifiedWeight (G : Gas N X) (β δ : Duration)
    (z : SlabPath N X × Config N X) : ℝ≥0∞ := by
  classical
  exact if z.1 ∈ G.survival then
    (G.Z β)⁻¹ * kernelMass G (halfDuration (complementDuration β δ)) (z.2, z.1 zeroTime) *
      kernelMass G (halfDuration (complementDuration β δ)) (z.1 oneTime, z.2) else 0
def purifiedLaw (G : Gas N X) (β δ : Duration) : Measure (SlabPath N X × Config N X) :=
  ((freePathLaw G δ).prod G.spatial).withDensity (purifiedWeight G β δ)
def pathFamily (z : (Config N X × Config N X) × Slab N X) : SlabPath N X := z.2.2

def ThermalWeightsMeasurableStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val < β.val →
    Measurable (thermalWeight G β δ) ∧ Measurable (purifiedWeight G β δ)
def OrdinaryPathMarginalStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val < β.val →
    (oneSlabLaw G β δ).map pathFamily = thermalPathLaw G β δ
def PurifiedPathMarginalStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val < β.val →
    (purifiedLaw G β δ).map Prod.fst = thermalPathLaw G β δ
def ThermalIdentificationStatement : Prop := Physical fun N X _ _ G =>
  ∀ (β δ : Duration), δ.val < β.val →
    IsProbabilityMeasure (purifiedLaw G β δ) ∧
    (oneSlabLaw G β δ).map pathFamily = (purifiedLaw G β δ).map Prod.fst ∧
    ∀ E : Set (SlabPath N X), MeasurableSet E →
      (oneSlabLaw G β δ) (pathFamily ⁻¹' E) = (purifiedLaw G β δ) (Prod.fst ⁻¹' E)

theorem thermal_identification_at (G : Gas N X) (β δ : Duration)
    (hP : IsProbabilityMeasure (oneSlabLaw G β δ))
    (hOrd : (oneSlabLaw G β δ).map pathFamily = thermalPathLaw G β δ)
    (hPur : (purifiedLaw G β δ).map Prod.fst = thermalPathLaw G β δ) :
    IsProbabilityMeasure (purifiedLaw G β δ) ∧
    (oneSlabLaw G β δ).map pathFamily = (purifiedLaw G β δ).map Prod.fst ∧
    ∀ E : Set (SlabPath N X), MeasurableSet E →
      (oneSlabLaw G β δ) (pathFamily ⁻¹' E) = (purifiedLaw G β δ) (Prod.fst ⁻¹' E) := by
  have heq := hOrd.trans hPur.symm
  haveI := hP
  haveI : IsProbabilityMeasure ((purifiedLaw G β δ).map Prod.fst) := by
    rw [← heq]
    infer_instance
  refine ⟨Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable, heq, ?_⟩
  intro E hE
  have hf : Measurable (pathFamily (N := N) (X := X)) := measurable_snd.comp measurable_snd
  rw [← Measure.map_apply hf hE, ← Measure.map_apply measurable_fst hE, heq]

theorem assemble_thermal (hP : OneSlabProbabilityStatement)
    (hOrd : OrdinaryPathMarginalStatement) (hPur : PurifiedPathMarginalStatement) :
    ThermalIdentificationStatement := by
  constructor
  · intro N L a hs β δ hlt
    exact thermal_identification_at _ β δ (hP.1 N L a hs β δ hlt)
      (hOrd.1 N L a hs β δ hlt) (hPur.1 N L a hs β δ hlt)
  · intro N L a Ω x₀ hs β δ hlt
    exact thermal_identification_at _ β δ (hP.2 N L a Ω x₀ hs β δ hlt)
      (hOrd.2 N L a Ω x₀ hs β δ hlt) (hPur.2 N L a Ω x₀ hs β δ hlt)

end SFLean.Full.Slabs
