module

public import SFLean.W.SLW021.Foundations
public import SFLean.W.PATH009.GaussianLattice
public import SFLean.W.PATH024.Normalizer

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW021
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem sectorLaw_mass (N : ℕ) (L : Length) (β : Duration)
    (π : Equiv.Perm (Fin N)) (k : Sector N) :
    sectorLaw N L β π k univ = ∫⁻ X,
      endpointWeight N β X (liftedEndpoint N L (fun i => X (π i)) k) ∂startLaw N L := by
  rw [SFLean.Full.W.PATH024.sectorLaw_apply N L β π k univ MeasurableSet.univ]
  apply lintegral_congr
  intro X
  exact SFLean.Full.W.PATH005.euclidean_bridge_univ N β X _

theorem sector_sum_bound (N : ℕ) (L : Length) (β : Duration)
    (π : Equiv.Perm (Fin N)) (C : ℝ) (hC : ∀ z : R3,
      (∑' k : Fin 3 → ℤ, ENNReal.ofReal (heatDensity β (z + L.val • integerVector k))) ≤
        ENNReal.ofReal C) :
    (∑' k : Sector N, sectorLaw N L β π k univ) ≤
      ENNReal.ofReal C ^ N * startLaw N L univ := by
  have hm (k : Sector N) : Measurable (fun X : Start N =>
      endpointWeight N β X (liftedEndpoint N L (fun i => X (π i)) k)) := by
    unfold endpointWeight heatDensity liftedEndpoint
    fun_prop
  calc
    _ = ∑' k : Sector N, ∫⁻ X,
        endpointWeight N β X (liftedEndpoint N L (fun i => X (π i)) k) ∂startLaw N L :=
      tsum_congr fun k => sectorLaw_mass N L β π k
    _ = ∫⁻ X, ∑' k : Sector N,
        endpointWeight N β X (liftedEndpoint N L (fun i => X (π i)) k) ∂startLaw N L :=
      (lintegral_tsum fun k => (hm k).aemeasurable).symm
    _ ≤ ∫⁻ _ : Start N, ENNReal.ofReal C ^ N ∂startLaw N L := by
      apply lintegral_mono
      intro X
      unfold endpointWeight liftedEndpoint
      simp_rw [add_sub_right_comm]
      rw [SFLean.Full.W.PATH024.tsum_fin_prod N (fun i k => ENNReal.ofReal
        (heatDensity β (X (π i) - X i + L.val • integerVector k)))]
      calc
        _ ≤ ∏ _ : Fin N, ENNReal.ofReal C := Finset.prod_le_prod fun i _ => hC _
        _ = _ := by simp
    _ = _ := lintegral_const _

theorem torusPartition_ne_top (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    partition N L a β ≠ ⊤ := by
  obtain ⟨C, _, hC⟩ := SFLean.Full.W.PATH009.GaussianLatticeBoundStatement_holds L β
  have hb (π : Equiv.Perm (Fin N)) :
      (∑' k : Sector N, sectorLaw N L β π k univ) < ⊤ :=
    (sector_sum_bound N L β π C hC).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
        (SFLean.Full.W.PATH024.startLaw_finite N L))
  have htotal : (Measure.sum fun π : Equiv.Perm (Fin N) =>
      Measure.sum fun k : Sector N => sectorLaw N L β π k) univ < ⊤ := by
    simp only [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun π _ => hb π
  change (rawBose N L a β) univ ≠ ⊤
  unfold rawBose
  rw [Measure.smul_apply, smul_eq_mul]
  apply ne_of_lt
  apply ENNReal.mul_lt_top
  · exact ENNReal.inv_lt_top.mpr (by exact_mod_cast Nat.factorial_pos N)
  · rw [Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans_lt htotal

theorem containerSectorLaw_mass_le (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (β : Duration) (π : Equiv.Perm (Fin N)) :
    containerSectorLaw N L a Ω β π univ ≤
      endpointWeight N β 0 0 * (configurationLebesgue N).restrict
        (containerAllowed N L a Ω) univ := by
  rw [containerSectorLaw, Measure.bind_apply MeasurableSet.univ
    (SFLean.Full.W.PATH005.measurable_container_kernel N β π).aemeasurable]
  calc
    _ ≤ ∫⁻ _X, endpointWeight N β 0 0
        ∂(configurationLebesgue N).restrict (containerAllowed N L a Ω) := by
      apply lintegral_mono
      intro X
      have htag : Measurable (fun x : ContainerPath N =>
          ((⟨π, π.bijective⟩ : PermCode N), x)) := measurable_const.prodMk measurable_id
      change ((euclideanBridge N β X (fun i => X (π i))).map
        (fun x => ((⟨π, π.bijective⟩ : PermCode N), x))) univ ≤ endpointWeight N β 0 0
      rw [Measure.map_apply htag MeasurableSet.univ]
      exact SFLean.Full.W.PATH005.euclidean_bridge_le N β X _ univ
    _ = _ := lintegral_const _

theorem containerPartition_ne_top (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (β : Duration) (hΩ : Bornology.IsBounded Ω) :
    containerPartition N L a Ω β ≠ ⊤ := by
  have : IsFiniteMeasure ((configurationLebesgue N).restrict (containerAllowed N L a Ω)) :=
    isFiniteMeasure_restrict.mpr
      (SFLean.Full.W.PATH005.container_allowed_measure_lt_top N L a Ω hΩ).ne
  have hb (π : Equiv.Perm (Fin N)) : containerSectorLaw N L a Ω β π univ < ⊤ :=
    (containerSectorLaw_mass_le N L a Ω β π).trans_lt
      (ENNReal.mul_lt_top
        (lt_top_iff_ne_top.mpr (SFLean.Full.W.PATH005.endpoint_weight_ne_top N β 0 0))
        (measure_lt_top _ _))
  have htotal : (Measure.sum fun π : Equiv.Perm (Fin N) =>
      containerSectorLaw N L a Ω β π) univ < ⊤ := by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun π _ => hb π
  change (rawContainerBose N L a Ω β) univ ≠ ⊤
  unfold rawContainerBose
  rw [Measure.smul_apply, smul_eq_mul]
  apply ne_of_lt
  apply ENNReal.mul_lt_top
  · exact ENNReal.inv_lt_top.mpr (by exact_mod_cast Nat.factorial_pos N)
  · rw [Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans_lt htotal

theorem NormalizerFiniteStatement_holds : SFLean.Full.Slabs.NormalizerFiniteStatement := by
  constructor
  · intro N L a _ β
    exact torusPartition_ne_top N L a β
  · intro N L a Ω x₀ hs β
    exact containerPartition_ne_top N L a Ω β hs.2.2.2.1

end SFLean.Full.W.SLW021
