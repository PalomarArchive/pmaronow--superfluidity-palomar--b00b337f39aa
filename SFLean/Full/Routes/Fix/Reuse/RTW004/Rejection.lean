module

-- Reused proof work from RTW004.
public import SFLean.Full.Routes.ConsumerBridge
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW004

open SFLean.Full.Routes

def finiteField {K : ℕ} (V : Finset (Cell K)) : Cell K → Bool :=
  fun x => decide (x ∈ V)

theorem finiteField_measurable (K : ℕ) :
    Measurable (finiteField (K := K)) :=
  measurable_of_countable _

theorem finiteField_set {K : ℕ} (V : Finset (Cell K)) :
    {x | finiteField V x = true} = (V : Set (Cell K)) := by
  ext x
  simp [finiteField]

theorem finiteFieldRarity : FiniteFieldRarityStatement := by
  intro K ν p hν _hp hr
  have : IsProbabilityMeasure ν := hν
  refine ⟨inferInstance, ?_⟩
  intro F
  have hm : MeasurableSet {B : Cell K → Bool | ∀ x ∈ F, B x = true} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply x) measurable_const
  change (ν.map (finiteField (K := K))) {B | ∀ x ∈ F, B x = true} ≤ _
  rw [Measure.map_apply (finiteField_measurable K) hm]
  convert hr F using 1
  congr 1
  ext V
  simp [finiteField, Finset.subset_iff]

theorem rejection_integral_le {A B Ω : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]
    (ν : Measure A) (μ : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (f : A → B) (hf : Measurable f) (s : Set (B × Ω)) (hs : MeasurableSet s)
    (c : ℝ≥0∞) (h : ∀ ω, ν.map f {b | (b, ω) ∈ s} ≤ c) :
    (∫⁻ a, μ {ω | (f a, ω) ∈ s} ∂ν) ≤ c := by
  calc
    _ = ∫⁻ b, μ {ω | (b, ω) ∈ s} ∂ν.map f :=
      (lintegral_map (measurable_measure_prodMk_left hs) hf).symm
    _ = ((ν.map f).prod μ) s := (Measure.prod_apply hs).symm
    _ = ∫⁻ ω, ν.map f {b | (b, ω) ∈ s} ∂μ := Measure.prod_apply_symm hs
    _ ≤ ∫⁻ _, c ∂μ := lintegral_mono h
    _ = c := by simp

theorem RejectionFubiniStatement_holds : SFLean.Full.Routes.RejectionFubiniStatement := by
  intro hseed hmeas hfinite hreject
  rcases hreject with ⟨C, hC, hw, ha⟩
  refine ⟨C, hC, ?_, ?_⟩
  · intro K hK ν p hν hp hsmall hr
    have : IsProbabilityMeasure ν := hν
    have : IsProbabilityMeasure (windingLaw K) := (hseed.1 K hK).1
    let s : Set ((Cell K → Bool) × WindingSeed K) :=
      {z | windingRouter K {a | z.1 a = true} z.2 = none}
    have hs : MeasurableSet s :=
      (hmeas.2.1 K hK) (show @MeasurableSet _ ⊤ {none} from trivial)
    have hrare := hfinite K ν p hν hp hr
    have h := rejection_integral_le ν (windingLaw K) finiteField (finiteField_measurable K)
      s hs (ENNReal.ofReal (C*p)) (fun ω => hw K hK ω (ν.map finiteField) p
        hrare.1 hp hsmall hrare.2)
    simpa only [s, Set.mem_ofPred_eq, finiteField_set] using h
  · intro H hH x ν p hν hp hsmall hr
    have : IsProbabilityMeasure ν := hν
    have : IsProbabilityMeasure (areaLaw H) := (hseed.2 H hH).1
    let s : Set ((Vertex → Bool) × AreaSeed H) :=
      {z | areaRouter H x {a | z.1 a = true} z.2 = none}
    have hs : MeasurableSet s :=
      (hmeas.2.2 H hH x) (show @MeasurableSet _ ⊤ {none} from trivial)
    have hrare := hfinite 0 ν p hν hp hr
    have h := rejection_integral_le ν (areaLaw H) finiteField (finiteField_measurable 0)
      s hs (ENNReal.ofReal (C*p)) (fun ω => ha H hH x ω (ν.map finiteField) p
        hrare.1 hp hsmall hrare.2)
    simpa only [s, Set.mem_ofPred_eq, finiteField_set] using h

theorem finiteRejection_of_inputs (hseed : SeedLawsStatement)
    (hmeas : AllFieldRouterMeasurableStatement) (hreject : SeedwiseRejectionStatement) :
    FiniteRejectionStatement :=
  RejectionFubiniStatement_holds hseed hmeas finiteFieldRarity hreject

end SFLean.Full.Routes.Fix.Reuse.RTW004
