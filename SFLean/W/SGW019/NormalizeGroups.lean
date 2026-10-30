module

public import SFLean.Full.Surgery.IntegrationNodes
public import SFLean.Proofs.Variance.Final

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Full.W.SGW019

open SFLean.SkeletonB SFLean.Full.Surgery

/-- A finite divergence bound controls a probability density and its centered square. -/
lemma probability_density_control {X : Type} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : X → ℝ≥0∞) (C : ℝ) (hL : Measurable L)
    (hν : ν = μ.withDensity L) (hC : 0 ≤ C)
    (hbound : SFLean.Variance.chiSq ν μ ≤ ENNReal.ofReal C) :
    MemLp (fun x => (L x).toReal) 2 μ ∧
    (∀ᵐ x ∂μ, L x ≠ ⊤) ∧
    Integrable (fun x => (L x).toReal) μ ∧
    (∫ x, (L x).toReal ∂μ) = 1 ∧
    Integrable (fun x => ((L x).toReal - 1) ^ 2) μ ∧
    (∫ x, ((L x).toReal - 1) ^ 2 ∂μ) ≤ C := by
  have hapi := SFLean.Variance.chi_square_api_final.2.2 ν μ L hL hν
  have hfinite : SFLean.Variance.chiSq ν μ < ∞ :=
    lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
  have hmass := SFLean.Variance.chi_square_density_mass ν μ L hν
  have hint : Integrable (fun x => (L x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hL.aemeasurable
      (by rw [hmass]; exact ENNReal.one_ne_top)
  have hnorm : (∫ x, (L x).toReal ∂μ) = 1 := by
    rw [integral_toReal hL.aemeasurable hapi.1, hmass, ENNReal.toReal_one]
  have hsq := hapi.2.2.2 hfinite
  refine ⟨hapi.2.1.mp hfinite, hapi.1.mono (fun _ hx => hx.ne), hint, hnorm,
    hsq.1, ?_⟩
  rw [← hsq.2]
  calc
    (SFLean.Variance.chiSq ν μ).toReal ≤ (ENNReal.ofReal C).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    _ = C := ENNReal.toReal_ofReal hC

/-- Normalize the glued group densities and bound their real diagonal products. -/
theorem NormalizeGroupsStatement_holds (S : SurgeryModel) :
    SFLean.Full.Surgery.NormalizeGroupsStatement S := by
  intro hglue hbound h6 hend henv hn hjoint hmix hf
    r K p px lam εmax crec hch hi
  have hglued := hglue hjoint hmix hf r K p px lam εmax crec hch hi
  have hone := hbound hglue h6 hend henv hn hjoint hmix hf
    r K p px lam εmax crec hch hi
  have : IsProbabilityMeasure S.μ := hi.1.2.2.2.2.2.2.1
  have h5 := hi.2.2.2.2.1
  rcases h5 with ⟨hG, hCell, henvm, hprob, hk, hp0, hpenv, hR, hRc,
    hRoute, hList, hbad, hvuln, h5a, h5c, h5d⟩
  have hconstructed := hjoint hi.1 hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.1 hRoute hprob
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr hi.2.2.2.2.2.2.2.1
  have hnonneg : 0 ≤ Cstar r εmax crec / (K : ℝ) := div_nonneg hone.1 hK.le
  have hdata (a : ℕ) (ha : a ∈ Finset.Icc 1 S.m) := by
    have : IsMarkovKernel (S.QGroup a) := (hconstructed.2.1 a ha).2.1
    exact probability_density_control S.μ (S.μ.bind (S.QGroup a))
      (S.groupDensity a) (Cstar r εmax crec / (K : ℝ))
      (hconstructed.2.1 a ha).2.2.2.1 (hglued a ha).1 hnonneg (hone.2 a ha)
  constructor
  · intro a ha
    have hd := hdata a ha
    exact ⟨(hglued a ha).1, (hglued a ha).2.1, hd.1, hd.2.1, hd.2.2.1,
      hd.2.2.2.1, (hglued a ha).2.2, hone.2 a ha⟩
  · intro a ha
    have hd := hdata a ha
    constructor
    · change Integrable (fun x =>
        ((S.groupDensity a x).toReal - 1) * ((S.groupDensity a x).toReal - 1)) S.μ
      simpa only [pow_two] using hd.2.2.2.2.1
    · simpa only [CrossProduct, pow_two] using hd.2.2.2.2.2

end SFLean.Full.W.SGW019
