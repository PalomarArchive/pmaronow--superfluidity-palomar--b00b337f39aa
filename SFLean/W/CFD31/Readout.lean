module

public import SFLean.W.CFD31.Covariance
public import SFLean.W.CFD31.Kernel
public import SFLean.Full.Contrib.CFD31.SliceDomain
public import SFLean.W.AFD26.CovarianceDomain
public import SFLean.W.AFD27.SectorSum

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD31
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.DEDUP16 SFLean.Full.W.THW071

theorem sectorSlice_mem_formDomain {g : Geometry} {J a b : ℕ} {r : ℝ}
    {O : Set Point} {m : Masks} (hm : masksValid g O m) {σ : State g J}
    (hσ : stateValid r univ σ) (j : Fin (J+1))
    {F : Config a × Config b → Config J} (hF : Measurable F) (ι : Fin a → Fin J)
    (hd : ∀ u ∈ formDomain g r J univ true, ∀ᵐ Z ∂configLaw g b,
      coordinateJetSlice F ι (AFD27.colorJet hm (firstLabels J j.val) u) Z ∈
        formDomain g r a univ true) :
    ∀ᵐ z ∂Measure.count.prod (configLaw g b),
      sectorSlice hm σ j F ι z ∈ formDomain g r a univ true := by
  let := THW008.configLaw_sigmaFinite g b
  borelize (Jet g a)
  apply (Measure.ae_prod_iff_ae_ae
    ((formDomain_closed g r a univ true).measurableSet.preimage
      (sectorSlice_stronglyMeasurable hm σ j hF ι).measurable)).mpr
  apply Measure.ae_count_iff.mpr
  intro n
  by_cases hn : 0 < σ.weight n
  · filter_upwards [hd (σ.vector n) (hσ.2.2.1 n hn).1] with Z hZ
    rw [sectorSlice_eq]
    exact (THW019.formSubmodule g r a univ true).smul_mem _
      ((THW019.formSubmodule g r a univ true).smul_mem _ hZ)
  · have hz := le_antisymm (le_of_not_gt hn) (hσ.1 n)
    filter_upwards [] with Z
    rw [sectorSlice_eq, hz, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, smul_zero]
    exact (THW019.formSubmodule g r a univ true).zero_mem

theorem sectorSlice_kinetic_readout {g : Geometry} {J a b : ℕ} {r : ℝ}
    {O : Set Point} {m : Masks} (hm : masksValid g O m) {σ : State g J}
    (hσ : stateValid r univ σ) (hk : finiteKinetic σ) (j : Fin (J+1))
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J)
    (hd : ∀ u ∈ formDomain g r J univ true, ∀ᵐ Z ∂configLaw g b,
      coordinateJetSlice F ι (AFD27.colorJet hm (firstLabels J j.val) u) Z ∈
        formDomain g r a univ true)
    {τ : State g a} {w : ℝ} (hw : 0 ≤ w)
    (hweight : w = (Nat.choose J j.val : ℝ) * expect σ (fun X => sectorFactor m j.val X ^ 2))
    (hτ : 0 < w → stateValid r univ τ ∧ finiteKinetic τ)
    (hrel : 0 < w → ∀ᵐ X ∂configLaw g a, ∀ᵐ Y ∂configLaw g a,
      Integrable (fun Z => sectorKernel σ m j.val (F (X,Z)) (F (Y,Z))) (configLaw g b) ∧
      stateKernel τ X Y = (∫ Z, sectorKernel σ m j.val (F (X,Z)) (F (Y,Z))
        ∂configLaw g b) / (w : ℂ)) :
    (∫ z, kinetic (sectorSlice hm σ j F ι z)
      ∂Measure.count.prod (configLaw g b)) = w * stateKinetic τ := by
  have hv := sectorSlice_memLp hm (THX006.stateValid_spectral hσ) hk j hF ι
  have hf := sectorSlice_mem_formDomain hm hσ j hF.measurable ι hd
  have hmass := (sectorSlice_scalar_integral hm hσ hk j hF ι).trans hweight.symm
  by_cases hpos : 0 < w
  · exact integral_kinetic_eq_weight_mul hv hf (hτ hpos).1 (hτ hpos).2 hw hmass
      (sectorSlice_pair hm (THX006.stateValid_spectral hσ) hk j hF ι
        (THX006.stateValid_spectral (hτ hpos).1) hpos (hrel hpos))
  · have hz := le_antisymm (le_of_not_gt hpos) hw
    rw [hz, zero_mul]
    exact integral_kinetic_eq_of_scalar_mass_zero hv hf (hmass.trans hz)

theorem sector_directional_summable {g : Geometry} {J a : ℕ}
    {O : Set Point} {m : Masks} (hm : masksValid g O m) {σ : State g J}
    (hσ : spectralStateValid σ) (hk : finiteKinetic σ) (j : Fin (J+1))
    (ι : Fin a → Fin J) : Summable (fun n => σ.weight n * ∑ p : Direction a,
      ‖(AFD27.colorJet hm (firstLabels J j.val) (σ.vector n)).2 (ι p.1,p.2)‖ ^ 2) := by
  simp_rw [Finset.mul_sum]
  apply summable_sum
  intro p _
  exact state_map_norm_sq_summable hσ hk
    (((ContinuousLinearMap.proj (ι p.1,p.2)).comp
      (ContinuousLinearMap.snd ℂ (Scalar g J) (Direction J → Scalar g J))).comp
        (AFD27.colorJet hm (firstLabels J j.val)))

theorem sector_kinetic_readout_of_domains
    (hi : SFLean.Full.Contrib.CFD31.InsideSliceDomainStatement)
    (ho : SFLean.Full.Contrib.CFD31.OutsideSliceDomainStatement)
    {p : Parameters} (hp : parametersValid p) {J : ℕ} {O : Set Point} {m : Masks}
    {σ : State p.geometry J} {l : LocalizationData p.geometry J}
    (hm : masksValid p.geometry O m) (hσ : stateValid (radius p) univ σ)
    (hk : finiteKinetic σ) (hl : localizationRelation σ m l) (hv : localizationValid p O l)
    (j : Fin (J+1)) :
    l.weight j * (stateKinetic (l.inside j) + stateKinetic (l.outside j)) =
      (Nat.choose J j.val : ℝ) * ∑' n, σ.weight n *
        kinetic (AFD27.colorJet hm (firstLabels J j.val) (σ.vector n)) := by
  have hfi := insideCoordinates_measurePreserving p.geometry j
  have hfo := outsideCoordinates_measurePreserving p.geometry j
  have hei := sectorSlice_kinetic_readout hm hσ hk j hfi (insideIndex j)
    (hi p hp J O m hm j) (hv.1 j) (hl.1 j)
    (fun hj => ⟨AFD26.stateValid_region_mono (subset_univ O) (hv.2.2 j hj).1,
      (hv.2.2 j hj).2.1⟩) (fun hj => (hl.2 j hj).1)
  have heo := sectorSlice_kinetic_readout hm hσ hk j hfo (outsideIndex j)
    (ho p hp J O m hm j) (hv.1 j) (hl.1 j)
    (fun hj => ⟨(hv.2.2 j hj).2.2.2.1, (hv.2.2 j hj).2.2.2.2.1⟩)
    (fun hj => (hl.2 j hj).2)
  rw [sectorSlice_integral_kinetic hm (THX006.stateValid_spectral hσ) hk j hfi] at hei
  rw [sectorSlice_integral_kinetic hm (THX006.stateValid_spectral hσ) hk j hfo] at heo
  rw [mul_add, ← hei, ← heo, ← mul_add,
    ← (sector_directional_summable hm (THX006.stateValid_spectral hσ) hk j
      (insideIndex j)).tsum_add
        (sector_directional_summable hm (THX006.stateValid_spectral hσ) hk j
          (outsideIndex j))]
  congr 1
  apply tsum_congr
  intro n
  rw [← mul_add, kinetic_coordinate_split]

theorem ColorKineticStatement_of_residuals
    (hi : SFLean.Full.Contrib.CFD31.InsideSliceDomainStatement)
    (ho : SFLean.Full.Contrib.CFD31.OutsideSliceDomainStatement) :
    SFLean.Full.Contrib.CFD.ColorKineticStatement := by
  intro p hp J O m σ l hm hσ hk hl hv
  rw [AFD27.mixed_numberSector_ims hm hσ hk]
  exact Finset.sum_congr rfl fun j _ =>
    (sector_kinetic_readout_of_domains hi ho hp hm hσ hk hl hv j).symm

theorem vacuum_color_kinetic {g : Geometry} (σ : State g 0)
    (m : Masks) (l : LocalizationData g 0) :
    stateKinetic σ + expect σ (particleSum (maskCost m)) =
      ∑ j, l.weight j * (stateKinetic (l.inside j) + stateKinetic (l.outside j)) := by
  simp [stateKinetic, kinetic, Direction, expect, particleSum]

end SFLean.Full.W.CFD31
