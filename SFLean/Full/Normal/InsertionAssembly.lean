module

public import SFLean.Full.Normal.BridgeNodes
public import SFLean.Full.Operators.Easy
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The exact one-step factor, its zero-particle base case, and the L4 insertion interface. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Normal
open SFLean.Full.Operators

theorem old_spectrum (h : TorusMinmaxSpectrumStatement) : OldSpectrumStatement := by
  intro n hn L a ha hne
  apply spectralJets_spec
  simpa only [twisted_zero, twistedPair_zero] using h n hn L a ha hne 0

def CanonicalTraceStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a β : ℝ), 0 < a → 0 < β →
    (torusAllowed n L a).Nonempty → 0 < canonicalHeat n L a β ∧ canonicalHeat n L a β ≠ ⊤

theorem canonical_trace (h : TorusHeatTraceStatement) : CanonicalTraceStatement := by
  intro n L a β ha hβ hne
  by_cases hn : n = 0
  · simp [canonicalHeat, hn]
  · have hh := h n (Nat.pos_of_ne_zero hn) L a ha hne 0 β hβ
    rw [twisted_zero] at hh
    simpa only [canonicalHeat, ite_eq_right hn] using ⟨hh.1, hh.2.1⟩

theorem distinguished_spectrum : DistinguishedSpectrumAssemblyStatement := by
  intro hclosed hcompact hinfinite hminmax hfree hgauss n L a ha hne
  obtain ⟨u, hu⟩ := hminmax n L _ _ _ (hclosed n L a).1 (hclosed n L a).2
    (hcompact n L a) (hinfinite n L a ha hne)
  refine ⟨⟨u, hu⟩, ?_⟩
  intro β hβ
  exact ⟨positiveHeat scalar _ kinetic hu.1 β,
    ne_top_of_le_ne_top (hgauss.1 (n + 1) L β hβ) (hfree n L a β hβ)⟩

theorem frame_heat_trace (hexpand : DistinguishedHeatExpansionStatement)
    (htonelli : HeatFrameTonelliStatement) : FrameHeatTraceStatement := by
  intro hdomain hspectrum htrial hframe n hn L a β ha hβ he hne
  have hnew := hdomain n L a ha he hne
  have hsum : (∑' k, ∑' p : Fin 3 → ℤ, ENNReal.ofReal (trialHeat n L a β k p)) =
      ∑' k, ∑' p : Fin 3 → ℤ, ∑' r, distinguishedWeight n L a β r *
        ENNReal.ofReal (‖inner ℂ (scalar (trialJet n L a k p))
          (scalar (distinguishedEigenJet n L a r))‖ ^ 2) := by
    apply tsum_congr
    intro k
    apply tsum_congr
    intro p
    have hmem : scalar (trialJet n L a k p) ∈ physicalSpace (distinguishedDomain n L a) :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨trialJet n L a k p, (htrial n hn L a ha he hne k p).1, rfl⟩)
    exact hexpand hspectrum n L a β ha hβ hnew ⟨scalar (trialJet n L a k p), hmem⟩
  rw [hsum]
  exact htonelli hdomain hspectrum hframe n hn L a β ha hβ he hne

theorem free_heat_lower (h : PoissonHeatIdentityStatement) : FreeHeatLowerStatement := by
  intro L β hβ
  obtain ⟨hf, he⟩ := h L β hβ
  refine ⟨hf, ?_⟩
  have hs : (1 : ℝ≥0∞) ≤ ∑' k : Fin 3 → ℤ,
      ENNReal.ofReal (Real.exp (-L.val ^ 2 * SFLean.Normal.zsq k / (4 * β))) := by
    have ht := ENNReal.le_tsum (f := fun k : Fin 3 → ℤ =>
        ENNReal.ofReal (Real.exp (-L.val ^ 2 * SFLean.Normal.zsq k / (4 * β)))) 0
    have hz : ENNReal.ofReal (Real.exp (-L.val ^ 2 * SFLean.Normal.zsq 0 / (4 * β))) = 1 := by
      norm_num [SFLean.Normal.zsq]
    rw [hz] at ht
    exact ht
  have hle : ENNReal.ofReal (L.val ^ 3 / SFLean.Normal.lam β ^ 3) ≤ freeHeat L β := by
    rw [he]
    simpa only [mul_one] using mul_le_mul_right hs (ENNReal.ofReal (L.val ^ 3 / SFLean.Normal.lam β ^ 3))
  have hl := ENNReal.toReal_mono hf hle
  have hnonneg : 0 ≤ L.val ^ 3 / SFLean.Normal.lam β ^ 3 :=
    div_nonneg (pow_nonneg L.property.le _) (pow_nonneg (Real.sqrt_nonneg _) _)
  simpa only [ENNReal.toReal_ofReal hnonneg] using hl

theorem insertion_ratio (hdomain : InsertionDomainStatement)
    (hthermal : ThermalInsertionStatement) (hcompare : PartialBoseTraceComparisonStatement)
    (hfree : FreeHeatLowerStatement) (hone : OneParticleHeatStatement) : InsertionRatioStatement := by
  intro n L a β ha hβ he hne
  refine ⟨hdomain n L a ha he hne, ?_⟩
  have hV : 0 < L.val ^ 3 := pow_pos L.property _
  have hlam : 0 < SFLean.Normal.lam β := by unfold SFLean.Normal.lam; positivity
  have hlam3 : 0 < SFLean.Normal.lam β ^ 3 := pow_pos hlam _
  have hd : 0 < 1 - exclusion n L a := sub_pos.mpr he
  by_cases hn : n = 0
  · subst n
    have hl := (hfree L β hβ).2
    rw [← hone L a β ha hβ] at hl
    change L.val ^ 3 / SFLean.Normal.lam β ^ 3 ≤ canonicalZ 1 L a β at hl
    have hh := (div_le_iff₀ hlam3).mp hl
    have hb : 1 ≤ SFLean.Normal.lam β ^ 3 / L.val ^ 3 * canonicalZ 1 L a β := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hV).2 (by nlinarith [hh])
    simpa [canonicalZ_zero, exclusion, gradientCost] using hb
  · have ht := hthermal n (Nat.pos_of_ne_zero hn) L a β ha hβ he hne
    have hc := hcompare n L a β ha hβ (hdomain n L a ha he hne)
    have hupper := ht.trans (div_le_div_of_nonneg_right hc hd.le)
    have hden : 0 < (L.val ^ 3 / SFLean.Normal.lam β ^ 3) *
        Real.exp (-β * gradientCost n L a) * (1 - exclusion n L a) := by positivity
    have hr : canonicalZ n L a β ≤
        ((n + 1 : ℕ) * canonicalZ (n + 1) L a β) /
          ((L.val ^ 3 / SFLean.Normal.lam β ^ 3) *
            Real.exp (-β * gradientCost n L a) * (1 - exclusion n L a)) := by
      apply (le_div_iff₀ hden).2
      have hh := (le_div_iff₀ hd).mp hupper
      simpa only [mul_assoc] using hh
    convert hr using 1
    rw [show -β * gradientCost n L a = -(β * gradientCost n L a) by ring, Real.exp_neg]
    field_simp

/-- Transport of the factor uses j-1 as a natural number and β as a real number. -/
theorem insertion_l4 (C : CycleMap) (h : InsertionRatioStatement) :
    SFLean.Normal.Lemma41Statement (gas C) := by
  intro j L a β hj hL ha hβ hne he
  have hLv : (lengthOfReal L).val = L := by simp [lengthOfReal, hL]
  have hj' : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub hj]
    norm_num
  have hex : exclusion (j - 1) (lengthOfReal L) a = SFLean.Normal.epsJ j L a := by
    simp only [exclusion, SFLean.Normal.epsJ, hLv, hcast]
  have hh := h (j - 1) (lengthOfReal L) a β ha hβ (hex.symm ▸ he) hne
  refine ⟨?_, ?_⟩
  · change (Defs.Paths.allowed j (lengthOfReal L) a).Nonempty
    rw [← hj']
    exact hh.1
  · have hcost : β * gradientCost (j - 1) (lengthOfReal L) a =
        152 * Real.pi / 3 * (β * ((j : ℝ) - 1) * a /
          ((1 - SFLean.Normal.epsJ j L a) * L ^ 3)) := by
      rw [gradientCost, hex, hLv, hcast]
      ring
    simpa only [gas, hj', hex, hLv, hcost] using hh.2

theorem basic_l4 (C : CycleMap) (htrace : CanonicalTraceStatement)
    (hprob : PathProbabilityStatement) : L4BasicStatement C := by
  constructor
  · intro N L a β hstd
    have hβ := hstd.2.2.2.1
    have ht := htrace N (lengthOfReal L) a β hstd.2.2.1 hβ hstd.2.2.2.2
    have hp := hprob N (lengthOfReal L) a (durationOfReal β) hstd.2.2.1 hstd.2.2.2.2
    refine ⟨?_, ?_⟩
    · exact ENNReal.toReal_pos ht.1.ne' ht.2
    · exact (Measure.isProbabilityMeasure_map_iff
        (embed_measurable N (lengthOfReal L)).aemeasurable).2 hp
  · intro L a β _ _ _
    refine ⟨zero_domain (lengthOfReal L) a, ?_⟩
    exact canonicalZ_zero (lengthOfReal L) a β

end SFLean.Full.Normal
