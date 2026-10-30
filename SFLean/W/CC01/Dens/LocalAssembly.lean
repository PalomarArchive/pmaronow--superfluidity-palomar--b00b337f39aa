module

public import SFLean.Full.Contrib.CC01.Dens.LocalFrame
public import SFLean.W.CC01.Dens.StratumAssembly

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Dens
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Contrib.CC01.Dens

theorem lintegral_allocationComponent_cuts (p : SlabParams) (L : Allocation p)
    (π : Equiv.Perm (Row p)) (f : Marked p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂allocationComponent p L π) =
      ((p.N.factorial : ℝ≥0∞) * partition p.N (side p) (r p) p.β)⁻¹ *
        ∫⁻ yz : Cuts p, ∫⁻ s, f (s,L) * allocationWeight p s L
          ∂SFLean.Full.W.F2LTO020.slabComponent p π yz
          ∂(torusLebesgue p.N (side p)).prod (torusLebesgue p.N (side p)) := by
  have hg : Measurable (fun s : SlabSample p => f (s,L) * allocationWeight p s L) :=
    (hf.comp (measurable_id.prodMk measurable_const)).mul (measurable_allocationWeight p L)
  rw [lintegral_allocationComponent p L π f hf, permutationSlab, lintegral_smul_measure,
    smul_eq_mul, Measure.lintegral_bind
      (SFLean.Full.W.F2LTO020.measurable_slabComponent p π).aemeasurable hg.aemeasurable]

theorem frozenStratum_weighted_tests
    (hb : HalfEventsBorelStatement) (hx : ExposureBorelStatement)
    (p : SlabParams) (hs : standing p) (L : Allocation p) (σ : Equiv.Perm (Row p))
    (hlocal : ∀ yz : Cuts p, ∀ f : Marked p → ℝ≥0∞, Measurable f →
      (∑ τ ∈ finiteClass (agreesOutside p L) σ,
        ∫⁻ s, f (s,L) * allocationWeight p s L
          ∂SFLean.Full.W.F2LTO020.slabComponent p τ yz) =
      ∫⁻ E, ∫⁻ z, f z * fiberWeight p L E z ∂(matchingRaw p E) ∂(frameComponent p L σ yz))
    (f : Marked p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂frozenStratum p L σ) =
      ∫⁻ E, ∫⁻ z, f z * fiberWeight p L E z ∂(matchingRaw p E) ∂(referenceBase p L σ) := by
  let c := ((p.N.factorial : ℝ≥0∞) * partition p.N (side p) (r p) p.β)⁻¹
  let I := finiteClass (agreesOutside p L) σ
  let G : Equiv.Perm (Row p) → Cuts p → ℝ≥0∞ := fun τ yz =>
    ∫⁻ s, f (s,L) * allocationWeight p s L ∂SFLean.Full.W.F2LTO020.slabComponent p τ yz
  have hg : Measurable (fun s : SlabSample p => f (s,L) * allocationWeight p s L) :=
    (hf.comp (measurable_id.prodMk measurable_const)).mul (measurable_allocationWeight p L)
  have hG (τ) : Measurable (G τ) := (Measure.measurable_lintegral hg).comp
    (SFLean.Full.W.F2LTO020.measurable_slabComponent p τ)
  let H : Exposed p → ℝ≥0∞ := fun E => ∫⁻ z, f z * fiberWeight p L E z ∂matchingRaw p E
  have hH : Measurable H := measurable_finite_lintegral (matchingRaw p)
    (measurable_matchingRaw hb hx p hs) (SFLean.Full.W.LTX020.matchingRaw_finite p) _
    ((hf.comp measurable_snd).mul (measurable_fiberWeight hx p hs L))
  calc
    _ = (I.card : ℝ≥0∞)⁻¹ * (c * ∫⁻ yz : Cuts p, ∑ τ ∈ I, G τ yz
        ∂(torusLebesgue p.N (side p)).prod (torusLebesgue p.N (side p))) := by
      rw [frozenStratum, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
      simp_rw [lintegral_allocationComponent_cuts p L _ f hf]
      rw [← Finset.mul_sum, ← lintegral_finsetSum I (fun τ _ => hG τ)]
    _ = (I.card : ℝ≥0∞)⁻¹ * (c * ∫⁻ yz : Cuts p,
        ∫⁻ E, H E ∂frameComponent p L σ yz
        ∂(torusLebesgue p.N (side p)).prod (torusLebesgue p.N (side p))) := by
      congr 2
      exact lintegral_congr fun yz => hlocal yz f hf
    _ = _ := by
      rw [referenceBase, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
        smul_eq_mul, Measure.lintegral_bind (measurable_frameComponent p L σ).aemeasurable hH.aemeasurable]

theorem frozenStratumRectangles_of_localFrame
    (hlocal : LocalFrameIdentityStatement) : FrozenStratumRectanglesStatement := by
  intro hb he ha hx hw hf hp hv p hs L σ
  have hloc := hlocal hb he ha hx hw hf hp hv p hs L σ
  refine ⟨referenceMeasure p L σ, ?_⟩
  intro U hU V hV
  let B := (expose p ⁻¹' U) ∩ V
  have hB : MeasurableSet B := ((hx p hs).1 hU).inter hV
  have hG := measurable_exposedWeight hb hx p hs L
  have hR := (SFLean.Full.W.LTX021.MatchingKernelBorelStatement_holds hb hx p hs V hV)
  have hpoint (E : Exposed p) (z : Marked p) :
      B.indicator (1 : Marked p → ℝ≥0∞) z * fiberWeight p L E z =
        U.indicator (fun E => V.indicator (1 : Marked p → ℝ≥0∞) z * fiberWeight p L E z) E := by
    by_cases hz : selected p z ∧ expose p z = E
    · by_cases hu : E ∈ U <;> by_cases hv : z ∈ V <;>
        simp [B, fiberWeight, hz, hz.2, hu, hv]
    · by_cases hu : E ∈ U <;> simp [hu, fiberWeight, hz]
  calc
    frozenStratum p L σ B = ∫⁻ z, B.indicator (1 : Marked p → ℝ≥0∞) z ∂frozenStratum p L σ :=
      (lintegral_indicator_one hB).symm
    _ = ∫⁻ E, ∫⁻ z, B.indicator (1 : Marked p → ℝ≥0∞) z * fiberWeight p L E z
        ∂(matchingRaw p E) ∂(referenceBase p L σ) :=
      frozenStratum_weighted_tests hb hx p hs L σ hloc _ (measurable_const.indicator hB)
    _ = ∫⁻ E in U, exposedWeight p L E * matchingRaw p E V ∂referenceBase p L σ := by
      rw [← lintegral_indicator hU]
      apply lintegral_congr
      intro E
      simp_rw [hpoint E]
      by_cases hu : E ∈ U
      · simp only [Set.indicator_of_mem hu]
        rw [weighted_matchingRaw_test hb hx hw hv p hs L E
          (V.indicator (1 : Marked p → ℝ≥0∞)) (measurable_const.indicator hV),
          lintegral_indicator_one hV]
      · simp [hu]
    _ = _ := by
      rw [referenceMeasure, setLIntegral_withDensity_eq_setLIntegral_mul _ hG hR hU]
      rfl

theorem densityFactorization_of_localFrame (hlocal : LocalFrameIdentityStatement) :
    SFLean.Full.Torus.DensityFactorizationStatement :=
  densityFactorization_of_frozenStrata (frozenStratumRectangles_of_localFrame hlocal)

end SFLean.Full.W.CC01.Dens
