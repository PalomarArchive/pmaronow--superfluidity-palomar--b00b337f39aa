module

public import SFLean.Full.Contrib.DEDUP16.SliceStatements
public import SFLean.W.DEDUP16.ColorDomain
public import SFLean.W.THX002.StateEntropy

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.DEDUP16

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.DEDUP16 SFLean.Full.W.THX006

theorem colorSliceEnsemble_mem_formDomain {g : Geometry} {J a b : ℕ}
    {O R : Set Point} {m : Masks} (hm : masksValid g O m) {σ : State g J}
    (hσ : spectralStateValid σ) (j : Fin (J+1)) (w r : ℝ)
    {F : Config a × Config b → Config J} (hF : Measurable F) (ι : Fin a → Fin J)
    (hform : ∀ n, 0 < σ.weight n → ∀ᵐ Z ∂configLaw g b,
      coordinateJetSlice F ι
        (SFLean.Full.W.AFD27.colorJet hm (SFLean.Full.W.THW071.firstLabels J j.val)
          (σ.vector n)) Z ∈ formDomain g r a R true) :
    ∀ᵐ z ∂Measure.count.prod (configLaw g b),
      colorSliceEnsemble hm σ j w F ι z ∈ formDomain g r a R true := by
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g b
  borelize (Jet g a)
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · apply Measure.ae_count_iff.mpr
    intro n
    by_cases hn : 0 < σ.weight n
    · filter_upwards [hform n hn] with Z hZ
      rw [colorSliceEnsemble_eq]
      exact (SFLean.Full.W.THW019.formSubmodule g r a R true).smul_mem _
        ((SFLean.Full.W.THW019.formSubmodule g r a R true).smul_mem _ hZ)
    · have hz : σ.weight n = 0 := le_antisymm (le_of_not_gt hn) (hσ.1 n)
      filter_upwards [] with Z
      rw [colorSliceEnsemble_eq, hz, Real.sqrt_zero, Complex.ofReal_zero, zero_smul,
        smul_zero]
      exact (SFLean.Full.W.THW019.formSubmodule g r a R true).zero_mem
  · exact (formDomain_closed g r a R true).measurableSet.preimage
      (colorSliceEnsemble_stronglyMeasurable hm σ j w hF ι).measurable

theorem covariance_eigenvector_of_pairing {Ω : Type*} [MeasurableSpace Ω]
    {g : Geometry} {a : ℕ} {μ : Measure Ω} {v : Ω → Jet g a}
    (hv : MemLp v 2 μ) {ρ : State g a} (hρ : spectralStateValid ρ)
    (hp : ∀ u f : Scalar g a, statePair ρ u f =
      ∫ z, inner ℂ u (v z).1 * inner ℂ (v z).1 f ∂μ)
    (n : ℕ) (hn : 0 < ρ.weight n) :
    covariance μ (fun z => (v z).1) (ρ.vector n).1 =
      (ρ.weight n : ℂ) • (ρ.vector n).1 := by
  have hs := (memLp_two_iff_integrable_sq_norm hv.fst.aestronglyMeasurable).mp hv.fst
  have he : covariance μ (fun z => (v z).1) (ρ.vector n).1 =
      SFLean.Full.W.THX002.stateOperator ρ (ρ.vector n).1 := by
    apply ext_inner_left ℂ
    intro u
    rw [covariance_pair hv.fst.aestronglyMeasurable hs,
      SFLean.Full.W.THX002.stateOperator_pair hρ, hp]
  exact he.trans (SFLean.Full.W.THX002.stateOperator_eigenvector hρ hn)

theorem InsideEnsembleStatement_of_slices
    (hi : InsideSliceDomainStatement) (hd : ColorSlicePairingStatement) :
    InsideEnsembleStatement := by
  intro p hg J O m σ l hO hm hσ hk hl j hj hρ
  let v := colorSliceEnsemble hm σ j (l.weight j) (insideCoordinates j) (insideIndex j)
  have hspec := stateValid_spectral hσ
  have hv : MemLp v 2 (Measure.count.prod (configLaw p.geometry (J-j.val))) :=
    colorSliceEnsemble_memLp hm hspec hk j (l.weight j)
      (insideCoordinates_measurePreserving p.geometry j) (insideIndex j)
  have hform : ∀ᵐ z ∂Measure.count.prod (configLaw p.geometry (J-j.val)),
      v z ∈ formDomain p.geometry (radius p) j.val O true := by
    apply colorSliceEnsemble_mem_formDomain hm hspec j (l.weight j) (radius p)
      (insideCoordinates_measurePreserving p.geometry j).measurable (insideIndex j)
    intro n hn
    exact hi p.geometry hg (radius p) J O hO m hm j (σ.vector n) (hσ.2.2.1 n hn).1
  have hpair := hd p.geometry J j.val (J-j.val) O m hm σ hspec hk j (l.weight j) hj
    (insideCoordinates j) (insideCoordinates_measurePreserving p.geometry j)
    (insideIndex j) (l.inside j) hρ (hl.2 j hj).1
  exact ⟨v, hv, hform, covariance_eigenvector_of_pairing hv hρ hpair⟩

theorem OutsideEnsembleStatement_of_slices
    (ho : OutsideSliceDomainStatement) (hd : ColorSlicePairingStatement) :
    OutsideEnsembleStatement := by
  intro p hg J O m σ l hO hm hσ hk hl j hj hρ
  let v := colorSliceEnsemble hm σ j (l.weight j) (outsideCoordinates j) (outsideIndex j)
  have hspec := stateValid_spectral hσ
  have hv : MemLp v 2 (Measure.count.prod (configLaw p.geometry j.val)) :=
    colorSliceEnsemble_memLp hm hspec hk j (l.weight j)
      (outsideCoordinates_measurePreserving p.geometry j) (outsideIndex j)
  have hform : ∀ᵐ z ∂Measure.count.prod (configLaw p.geometry j.val),
      v z ∈ formDomain p.geometry (radius p) (J-j.val) univ true := by
    apply colorSliceEnsemble_mem_formDomain hm hspec j (l.weight j) (radius p)
      (outsideCoordinates_measurePreserving p.geometry j).measurable (outsideIndex j)
    intro n hn
    exact ho p.geometry hg (radius p) J O hO m hm j (σ.vector n) (hσ.2.2.1 n hn).1
  have hpair := hd p.geometry J (J-j.val) j.val O m hm σ hspec hk j (l.weight j) hj
    (outsideCoordinates j) (outsideCoordinates_measurePreserving p.geometry j)
    (outsideIndex j) (l.outside j) hρ (hl.2 j hj).2
  exact ⟨v, hv, hform, covariance_eigenvector_of_pairing hv hρ hpair⟩

theorem ColorMarginalDomainsStatement_of_residuals
    (hi : InsideSliceDomainStatement) (ho : OutsideSliceDomainStatement)
    (hd : ColorSlicePairingStatement) :
    SFLean.Full.Contrib.DEDUP.ColorMarginalDomainsStatement :=
  ColorMarginalDomainsStatement_of_ensembles
    (InsideEnsembleStatement_of_slices hi hd) (OutsideEnsembleStatement_of_slices ho hd)

end SFLean.Full.W.DEDUP16
