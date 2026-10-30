module

public import SFLean.W.CMM07.Density
public import SFLean.W.CMM07.WeakSpectrum
public import SFLean.Full.Contrib.CMM07.SpectralGaps
public import SFLean.W.F2SAN008.SpectralReduction

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.CMM07
open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.CMM07

theorem countable_of_heatRegular {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Hamiltonian H I) (hK : HeatRegular K) : Countable I := by
  have hs := (hK.2 1 zero_lt_one).countable_support
  have he : Function.support (fun i => Real.exp (-1 * K.energy i)) = Set.univ := by
    exact Set.eq_univ_iff_forall.mpr fun i => (Real.exp_pos _).ne'
  rw [he] at hs
  exact Set.countable_univ_iff.mp hs

theorem formPair_basis_right {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Hamiltonian H I) (f : H) (i : I) :
    formPair K f (K.basis i) =
      (K.energy i : ℂ) * inner ℂ f (K.basis i) := by
  classical
  simp [formPair, orthonormal_iff_ite.mp K.basis.orthonormal, inner_conj_symm]

/-- The geometric and spectral obligations are passed separately. -/
theorem SectorSpectrumStatement_of_native_residuals
    (hdensity : NativeCoreDensityStatement)
    (hcompact : NativeCoreCompactEmbeddingStatement)
    (hexpansion : WeakEigenbasisFormExpansionStatement)
    (hheat : NativeWeakHeatSummabilityStatement) :
    SFLean.Full.Contrib.CMM.SectorSpectrumStatement := by
  classical
  intro a ha
  have hs : ∀ σ : Assignment a.q.N (a.nstar + 1),
      ∃ (I : Type) (K : Hamiltonian (SectorSpace a.geometry σ) I),
        (∀ f, f ∈ formDomain K ↔
          ∃ z ∈ closure (sectorSmoothCore a.geometry (pathCharts a) σ), z none = f) ∧
        ∀ z ∈ closure (sectorSmoothCore a.geometry (pathCharts a) σ),
          ∀ w ∈ closure (sectorSmoothCore a.geometry (pathCharts a) σ),
            formPair K (z none) (w none) = F2SAN001.sectorJetPair a.geometry 3 σ z w := by
    intro σ
    have hclosed := native_sector_closedForm a ha σ
    have hlaws := F2SAN001.sectorJetPair_laws a.geometry 3 σ
      (closure (sectorSmoothCore a.geometry (pathCharts a) σ))
    obtain ⟨I, K, u, hu, hus, hweak⟩ := exists_weakEigenjets
      (closure (sectorSmoothCore a.geometry (pathCharts a) σ))
      (F2SAN001.sectorJetValue a.geometry 3 σ) (F2SAN001.sectorJetPair a.geometry 3 σ)
      hclosed hlaws (hcompact a ha σ) (hdensity a ha σ)
    exact ⟨I, K, hexpansion (SectorSpace a.geometry σ) (Fin a.q.N × Fin 3)
      (closure (sectorSmoothCore a.geometry (pathCharts a) σ))
      (F2SAN001.sectorJetValue a.geometry 3 σ) (F2SAN001.sectorJetPair a.geometry 3 σ)
      I K u hclosed hlaws hu hus hweak⟩
  choose I K hdomain hpair using hs
  obtain ⟨grad, hgrad⟩ := F2SAN001.existsSectorGradients a.geometry (pathCharts a)
  have hjets : ∀ σ f, f ∈ formDomain (K σ) →
      assembledJet a.geometry σ f (grad σ f) ∈
        closure (sectorSmoothCore a.geometry (pathCharts a) σ) := by
    intro σ f hf
    exact hgrad σ f ((hdomain σ f).mp hf)
  have hID : SectorHamiltonianIdentificationStatement a.geometry 3
      (sectorSmoothCore a.geometry (pathCharts a)) K grad := by
    intro σ
    refine ⟨hdomain σ, hjets σ, ?_⟩
    intro f hf g hg
    exact hpair σ _ (hjets σ f hf) _ (hjets σ g hg)
  have hregular : ∀ σ, HeatRegular (K σ) := by
    intro σ
    have hb (i : I σ) := F2SAN008.basis_mem_formDomain (K σ) i
    have he (i : I σ) : (K σ).energy i =
        (∑ j, kineticCoefficient 3 σ j * ∑ c, ‖grad σ ((K σ).basis i) (j,c)‖ ^ 2) +
          sectorGap a.geometry σ :=
      F2SAN008.linked_basis_energy a K grad hID σ i
    refine ⟨⟨sectorGap a.geometry σ, ?_⟩, ?_⟩
    · intro i
      rw [he]
      apply le_add_of_nonneg_left
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg
      · cases h : σ j <;> simp [kineticCoefficient, h]
      · exact Finset.sum_nonneg fun c _ => sq_nonneg _
    · apply hheat a ha σ (I σ)
        (fun i => assembledJet a.geometry σ ((K σ).basis i) (grad σ ((K σ).basis i)))
        (K σ).energy
      · intro i
        exact hjets σ _ (hb i)
      · exact (K σ).basis.orthonormal
      · intro i z hz
        rw [← hpair σ z hz _ (hjets σ _ (hb i))]
        exact formPair_basis_right (K σ) (z none) i
  let D : SectorData (d := 3) a.geometry := ⟨I, K, grad⟩
  exact ⟨D, fun σ => countable_of_heatRegular (K σ) (hregular σ), hregular, grad, hID⟩

theorem SectorSpectrumStatement_of_residuals
    (hdensity : TorusCoreDensityStatement)
    (hcompact : NativeCoreCompactEmbeddingStatement)
    (hexpansion : WeakEigenbasisFormExpansionStatement)
    (hheat : NativeWeakHeatSummabilityStatement) :
    SFLean.Full.Contrib.CMM.SectorSpectrumStatement :=
  SectorSpectrumStatement_of_native_residuals
    (NativeCoreDensityStatement_of_torus hdensity) hcompact hexpansion hheat

end SFLean.Full.W.CMM07
