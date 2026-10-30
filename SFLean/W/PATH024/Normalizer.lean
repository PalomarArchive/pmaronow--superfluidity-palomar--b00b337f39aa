module

public import SFLean.W.PATH024.Geometry

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.PATH024
open SFLean.Full.Defs.Paths

attribute [local irreducible] euclideanBridge torusBridge killedKernel sectorLaw

theorem tsum_fin_prod {A : Type*} (n : ℕ) (f : Fin n → A → ℝ≥0∞) :
    (∑' k : Fin n → A, ∏ i, f i (k i)) = ∏ i, ∑' a, f i a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).tsum_eq]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

theorem measurable_sectorBridge (N : ℕ) (L : Length) (β : Duration)
    (π : Equiv.Perm (Fin N)) (k : Sector N) :
    Measurable (fun X : Start N =>
      (euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map
        (fun x => (⟨π, π.bijective⟩, projectedPath N L x) : ContainerPath N → Sample N L)) := by
  have hf : Measurable (fun X : Start N =>
      (X, liftedEndpoint N L (fun i => X (π i)) k)) := by
    unfold liftedEndpoint
    fun_prop
  exact (Measure.measurable_map _ (measurable_const.prodMk
    (continuous_projectedPath N L).measurable)).comp
      ((measurable_euclideanBridge N β).comp hf)

theorem sectorLaw_apply (N : ℕ) (L : Length) (β : Duration)
    (π : Equiv.Perm (Fin N)) (k : Sector N) (s : Set (Sample N L))
    (hs : MeasurableSet s) :
    sectorLaw N L β π k s = ∫⁻ X,
      euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)
        ((fun x => (⟨π, π.bijective⟩, projectedPath N L x)) ⁻¹' s) ∂startLaw N L := by
  rw [sectorLaw, Measure.bind_apply hs (measurable_sectorBridge N L β π k).aemeasurable]
  apply lintegral_congr
  intro X
  exact Measure.map_apply (measurable_const.prodMk
    (continuous_projectedPath N L).measurable) hs

theorem sectorLaw_mass (he : EuclideanEndpointStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) (k : Sector N) :
    sectorLaw N L β π k univ = ∫⁻ X,
      endpointWeight N β X (liftedEndpoint N L (fun i => X (π i)) k) ∂startLaw N L := by
  rw [sectorLaw_apply N L β π k univ MeasurableSet.univ]
  apply lintegral_congr
  intro X
  let : IsProbabilityMeasure (normalizedEuclideanBridge N β X
    (liftedEndpoint N L (fun i => X (π i)) k)) := (he N β X _).1
  simp [euclideanBridge]

theorem sector_sum_bound (he : EuclideanEndpointStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N))
    (C : ℝ) (hC : ∀ z : R3,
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
      tsum_congr fun k => sectorLaw_mass he N L β π k
    _ = ∫⁻ X, ∑' k : Sector N,
        endpointWeight N β X (liftedEndpoint N L (fun i => X (π i)) k) ∂startLaw N L :=
      (lintegral_tsum fun k => (hm k).aemeasurable).symm
    _ ≤ ∫⁻ _ : Start N, ENNReal.ofReal C ^ N ∂startLaw N L := by
      apply lintegral_mono
      intro X
      unfold endpointWeight liftedEndpoint
      simp_rw [add_sub_right_comm]
      rw [tsum_fin_prod N (fun i k => ENNReal.ofReal
        (heatDensity β (X (π i) - X i + L.val • integerVector k)))]
      calc
        _ ≤ ∏ _ : Fin N, ENNReal.ofReal C := Finset.prod_le_prod fun i _ => hC _
        _ = _ := by simp
    _ = _ := lintegral_const _

theorem NormalizerFiniteStatement_holds : SFLean.Full.Winding.NormalizerFiniteStatement := by
  intro hg he N L a β _
  obtain ⟨C, _, hC⟩ := hg L β
  have hb (π : Equiv.Perm (Fin N)) :
      (∑' k : Sector N, sectorLaw N L β π k univ) < ⊤ :=
    (sector_sum_bound he N L β π C hC).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
        (startLaw_finite N L))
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

end SFLean.Full.W.PATH024
