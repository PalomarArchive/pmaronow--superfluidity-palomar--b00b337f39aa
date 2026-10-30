module

public import SFLean.Imports.SkeletonB.Ch09
public import Mathlib.Data.Finset.Preimage
public import Mathlib.MeasureTheory.Measure.Map

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.F2LTO015

def enumerate {I : Type*} (E : Finset I) : Fin E.card ↪ I :=
  E.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

def encode {I : Type*} [DecidableEq I] (E U : Finset I) : Finset (Fin E.card) :=
  U.preimage (enumerate E) (enumerate E).injective.injOn

theorem enumerate_mem {I : Type*} (E : Finset I) (k : Fin E.card) :
    enumerate E k ∈ E := (E.equivFin.symm k).property

theorem encode_map {I : Type*} [DecidableEq I] (E : Finset I)
    (U : Finset (Fin E.card)) : encode E (U.map (enumerate E)) = U := by
  exact Finset.preimage_map _ _

theorem map_encode {I : Type*} [DecidableEq I] (E U : Finset I) (hU : U ⊆ E) :
    (encode E U).map (enumerate E) = U := by
  ext i
  constructor
  · intro hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_preimage.mp hk
  · intro hi
    refine Finset.mem_map.mpr ⟨E.equivFin ⟨i, hU hi⟩, ?_, ?_⟩
    · simpa [encode, enumerate] using hi
    · simp [enumerate]

theorem encode_card {I : Type*} [DecidableEq I] (E U : Finset I) (hU : U ⊆ E) :
    (encode E U).card = U.card := by
  rw [← Finset.card_map (enumerate E), map_encode E U hU]

theorem encode_inter_card {I : Type*} [DecidableEq I] (E U V : Finset I)
    (hV : V ⊆ E) : ((encode E U) ∩ encode E V).card = (U ∩ V).card := by
  have he : (encode E U) ∩ encode E V = encode E (U ∩ V) := by
    ext k
    simp [encode]
  rw [he, encode_card E (U ∩ V) (Finset.inter_subset_right.trans hV)]

theorem finite_sampling_shortage
    (hhyper : SFLean.SkeletonB.LemSlabHypergeometricStatement)
    {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I] [Countable I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E marks : Finset I)
    (hmarks : marks ⊆ E) (sample : Ω → Finset I) (hsample : Measurable sample)
    (M : ℕ) (hM : M ≤ E.card) (f : ℝ) (hf : f ∈ Ioc (0:ℝ) 1)
    (hfrac : f*E.card ≤ (marks.card : ℝ))
    (hsupport : ∀ᵐ x ∂μ, sample x ⊆ E ∧ (sample x).card = M)
    (huniform : ∀ U : Finset I, U ⊆ E → U.card = M →
      μ {x | sample x = U} = (Nat.choose E.card M : ℝ≥0∞)⁻¹) :
    μ {x | (((sample x) ∩ marks).card : ℝ) < f*M/2} ≤
      ENNReal.ofReal (Real.exp (-f*M/8)) := by
  classical
  let β : Measure (Finset (Fin E.card)) := μ.map (fun x => encode E (sample x))
  have henc : Measurable (fun x => encode E (sample x)) :=
    (measurable_of_countable (encode E)).comp hsample
  have htop : (inferInstance : MeasurableSpace (Finset (Fin E.card))) = ⊤ :=
    MeasurableSpace.ext fun A => iff_of_true MeasurableSet.of_discrete trivial
  have hcard : ∀ᵐ U ∂β, U.card = M := by
    apply (ae_map_iff henc.aemeasurable MeasurableSet.of_discrete).mpr
    filter_upwards [hsupport] with x hx
    rw [encode_card E (sample x) hx.1, hx.2]
  have hpoint (U : Finset (Fin E.card)) (hU : U.card = M) :
      β {U} = (Nat.choose E.card M : ℝ≥0∞)⁻¹ := by
    rw [show β = μ.map (fun x => encode E (sample x)) from rfl,
      Measure.map_apply henc MeasurableSet.of_discrete]
    calc
      _ = μ {x | sample x = U.map (enumerate E)} := by
        apply measure_congr
        filter_upwards [hsupport] with x hx
        apply propext
        change encode E (sample x) = U ↔ sample x = U.map (enumerate E)
        constructor
        · intro he
          rw [← map_encode E (sample x) hx.1, he]
        · intro he
          rw [he, encode_map]
      _ = _ := huniform _ (by
        intro i hi
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
        exact enumerate_mem E k) (by simpa using hU)
  have htail := hhyper E.card M htop β (encode E marks) f inferInstance hM hf
    (by rwa [encode_card E marks hmarks]) hcard hpoint
  rw [show β = μ.map (fun x => encode E (sample x)) from rfl,
    Measure.map_apply henc MeasurableSet.of_discrete] at htail
  simpa only [Set.preimage_ofPred_eq, encode_inter_card E _ marks hmarks] using htail

end SFLean.Full.W.F2LTO015
