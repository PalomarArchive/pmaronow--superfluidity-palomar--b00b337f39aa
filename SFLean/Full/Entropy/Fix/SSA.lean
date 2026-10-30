module

public import SFLean.Full.Entropy.Fix.Approximation

@[expose] public section

namespace SFLean.Full.Entropy.Fix
noncomputable section
open scoped BigOperators Topology ComplexOrder MatrixOrder
open Filter
variable {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]

theorem local_spectrum_facts_v2 (s : Triple A B C) (n : ℕ) (k : Fin 4) (p : ℕ → ℝ)
    (h : LocalSpectrumV2 s n k p) :
    (∀ i, p i ∈ Set.Icc 0 1) ∧ HasSum (fun i => Real.negMulLog (p i)) (localEntropyV2 s n k) := by
  fin_cases k <;> exact ⟨h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.2⟩

/-- Assembly of continuum SSA from the stated spectral and local-compression nodes. -/
theorem strong_subadditivity_v2
    (hres0 : PositiveSpectralResolutionStatement (coordinateBasis ((A × B) × C)))
    (hres1 : PositiveSpectralResolutionStatement (coordinateBasis B))
    (hres2 : PositiveSpectralResolutionStatement (coordinateBasis (A × B)))
    (hres3 : PositiveSpectralResolutionStatement (coordinateBasis (B × C)))
    (hent0 : SpectralEntropyTraceStatement (coordinateBasis ((A × B) × C)))
    (hent1 : SpectralEntropyTraceStatement (coordinateBasis B))
    (hent2 : SpectralEntropyTraceStatement (coordinateBasis (A × B)))
    (hent3 : SpectralEntropyTraceStatement (coordinateBasis (B × C)))
    (hmat : LocalSpectrumExistenceStatementV2 A B C)
    (hpos : LocalMatrixPositiveStatementV2 A B C)
    (hmass : LocalMassLimitStatementV2 A B C)
    (hbound : LocalSpectralBoundStatementV2 A B C)
    (hlim : LocalSpectralLimitStatementV2 A B C) : StrongSubadditivityStatement A B C := by
  intro s hc hd hf
  obtain ⟨v0,p0,hp0⟩ := hres0 _ hd.1
  obtain ⟨v1,p1,hp1⟩ := hres1 _ hd.2.1
  obtain ⟨v2,p2,hp2⟩ := hres2 _ hd.2.2.1
  obtain ⟨v3,p3,hp3⟩ := hres3 _ hd.2.2.2
  let p : Fin 4 → ℕ → ℝ := ![p0,p1,p2,p3]
  have hp : TripleResolution s p := ⟨⟨v0,hp0⟩, ⟨v1,hp1⟩, ⟨v2,hp2⟩, ⟨v3,hp3⟩⟩
  have hpF := triple_resolution_facts s p hd hf hp hent0 hent1 hent2 hent3
  choose q hq using fun n k => hmat n k s hd
  have hqF := fun n k => local_spectrum_facts_v2 s n k (q n k) (hq n k)
  have hz := hmass s hd
  have hzpos : ∀ᶠ n in atTop, 1/2 < localMassV2 s n :=
    (tendsto_order.1 hz).1 _ (by norm_num)
  have hqdom : ∀ k, ∀ᶠ n in atTop, ∀ i, q n k i ≤ 2 * p k i := by
    intro k
    filter_upwards [hzpos] with n hn i
    have hh := hbound s p q hc hd hp hq n k i
    have hnonneg := (hqF n k).1 i
    nlinarith [hnonneg.1]
  have hqlim : ∀ k i, Tendsto (fun n => q n k i) atTop (𝓝 (p k i)) := by
    intro k i
    have h := (hlim s p q hc hd hp hq k i).div hz (by norm_num : (1:ℝ) ≠ 0)
    have heq : (fun n => localMassV2 s n * q n k i / localMassV2 s n) =ᶠ[atTop]
        (fun n => q n k i) := by
      filter_upwards [hzpos] with n hn
      exact mul_div_cancel_left₀ _ (ne_of_gt (lt_trans (by norm_num) hn))
    simpa only [div_one] using h.congr' heq
  have hEnt : ∀ k, Tendsto (fun n => localEntropyV2 s n k) atTop (𝓝 (tripleEntropy s k)) := by
    intro k
    have h := dominated_entropy_limit (p k) (fun n => q n k) 2 (by norm_num)
      (hpF k).1 (hpF k).2.1 (hpF k).2.2.summable (fun n i => (hqF n k).1 i)
      (hqdom k) (hqlim k)
    simpa only [(fun n => (hqF n k).2.tsum_eq), (hpF k).2.2.tsum_eq] using h
  exact le_of_tendsto_of_tendsto ((hEnt 0).add (hEnt 1)) ((hEnt 2).add (hEnt 3))
    (Eventually.of_forall (fun n => finite_strong_subadditivity n _ (hpos s hd n).1))

end
end SFLean.Full.Entropy.Fix
