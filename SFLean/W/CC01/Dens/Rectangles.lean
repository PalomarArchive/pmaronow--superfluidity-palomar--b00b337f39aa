module

public import SFLean.Full.Contrib.CC01.Dens.Residuals
public import SFLean.W.LTX021.Matching
public import SFLean.W.LTX013.Probability
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.CC01.Dens
open SFLean.Full.Torus

/-- Finite fibers make the varying graph pushforward a measurable measure family. -/
theorem measurable_graph_family {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (R : X → Measure Y) (hR : Measurable R) (hfin : ∀ x, IsFiniteMeasure (R x)) :
    Measurable (fun x => (R x).map (fun y => (x, y))) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [Measure.map_apply measurable_prodMk_left hA]
  exact SFLean.Full.W.LTX021.measurable_fiber_eval R hR hfin hA

/-- Rectangle identities determine the joint graph law, including unbounded tests. -/
theorem joint_test_identity_of_rectangles {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (F : Y → X) (hF : Measurable F)
    (ν : Measure X) (R : X → Measure Y) (hR : Measurable R)
    (hfin : ∀ x, IsFiniteMeasure (R x))
    (hrect : ∀ U : Set X, MeasurableSet U → ∀ V : Set Y, MeasurableSet V →
      μ ((F ⁻¹' U) ∩ V) = ∫⁻ x in U, R x V ∂ν) :
    ∀ f : X × Y → ℝ≥0∞, Measurable f →
      (∫⁻ y, f (F y, y) ∂μ) = ∫⁻ x, ∫⁻ y, f (x, y) ∂(R x) ∂ν := by
  let J : Measure (X × Y) := ν.bind (fun x => (R x).map (fun y => (x, y)))
  have hG : Measurable (fun x => (R x).map (fun y => (x, y))) :=
    measurable_graph_family R hR hfin
  have hgraph : Measurable (fun y => (F y, y)) := hF.prodMk measurable_id
  have hjoint : μ.map (fun y => (F y, y)) = J := by
    apply Measure.ext_prod
    intro U V hU hV
    rw [Measure.map_apply hgraph (hU.prod hV)]
    change μ ((F ⁻¹' U) ∩ V) = J (U ×ˢ V)
    rw [hrect U hU V hV]
    dsimp only [J]
    rw [Measure.bind_apply (hU.prod hV) hG.aemeasurable]
    symm
    calc
      _ = ∫⁻ x, U.indicator (fun x => R x V) x ∂ν := by
        apply lintegral_congr
        intro x
        rw [Measure.map_apply measurable_prodMk_left (hU.prod hV)]
        by_cases hx : x ∈ U <;> simp [hx]
      _ = _ := lintegral_indicator hU _
  intro f hf
  calc
    _ = ∫⁻ z, f z ∂μ.map (fun y => (F y, y)) := (lintegral_map hf hgraph).symm
    _ = ∫⁻ z, f z ∂J := by rw [hjoint]
    _ = ∫⁻ x, ∫⁻ z, f z ∂((R x).map (fun y => (x, y))) ∂ν :=
      Measure.lintegral_bind hG.aemeasurable hf.aemeasurable
    _ = _ := lintegral_congr fun x => lintegral_map hf measurable_prodMk_left

/-- A single reference measure with the rectangle identity supplies every joint test. -/
theorem factorization_of_rectangles (hb : HalfEventsBorelStatement)
    (hx : ExposureBorelStatement) (p : SlabParams) (hs : standing p)
    (νref : Measure (Exposed p))
    (hrect : ∀ U : Set (Exposed p), MeasurableSet U →
      ∀ V : Set (Marked p), MeasurableSet V →
      markedSlab p ((expose p ⁻¹' U) ∩ V) = ∫⁻ E in U, matchingRaw p E V ∂νref) :
    Factorization p := by
  haveI : IsProbabilityMeasure (markedSlab p) :=
    (SFLean.Full.W.LTX013.SlabProbabilityStatement_holds p hs).2.1
  have hR : Measurable (matchingRaw p) := by
    apply Measure.measurable_of_measurable_coe
    exact SFLean.Full.W.LTX021.MatchingKernelBorelStatement_holds hb hx p hs
  have hfin (E : Exposed p) : IsFiniteMeasure (matchingRaw p E) := by
    have hpiece (π : Equiv.Perm (Row p)) : IsFiniteMeasure (matchingMeasure p E π) := by
      letI := SFLean.Full.W.LTX021.referenceProduct_finite p hs E π
      unfold matchingMeasure
      split_ifs <;> infer_instance
    letI := hpiece
    unfold matchingRaw
    infer_instance
  exact ⟨νref, joint_test_identity_of_rectangles (markedSlab p) (expose p)
    (hx p hs).1 νref (matchingRaw p) hR hfin hrect⟩

theorem densityFactorization_of_rectangles
    (hrect : SFLean.Full.Contrib.CC01.Dens.ExposureRectanglesStatement) :
    SFLean.Full.Torus.DensityFactorizationStatement := by
  intro hb he ha hx hw hf hp hv p hs
  obtain ⟨νref, hν⟩ := hrect hb he ha hx hw hf hp hv p hs
  exact factorization_of_rectangles hb hx p hs νref hν

end SFLean.Full.W.CC01.Dens
