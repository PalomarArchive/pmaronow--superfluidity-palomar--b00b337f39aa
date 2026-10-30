module

public import SFLean.Full.Slabs.Foundations
public import SFLean.W.PATH005.Kernel
public import SFLean.W.PATH009.GaussianLattice
public import SFLean.W.PATH024.Normalizer

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW032
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem torusBridge_mass_bound (N : ℕ) (L : Length) (s : Duration)
    (C : ℝ) (hC : ∀ z : R3,
      (∑' k : Fin 3 → ℤ, ENNReal.ofReal (heatDensity s (z + L.val • integerVector k))) ≤
        ENNReal.ofReal C) (Y Z : Start N) :
    torusBridge N L s Y Z univ ≤ ENNReal.ofReal C ^ N := by
  simp only [torusBridge, Measure.sum_apply _ MeasurableSet.univ,
    Measure.map_apply (PATH024.continuous_projectedPath N L).measurable MeasurableSet.univ,
    preimage_univ, PATH005.euclidean_bridge_univ]
  unfold endpointWeight liftedEndpoint
  simp_rw [add_sub_right_comm]
  rw [PATH024.tsum_fin_prod N (fun i k =>
    ENNReal.ofReal (heatDensity s (Z i - Y i + L.val • integerVector k)))]
  calc
    _ ≤ ∏ _ : Fin N, ENNReal.ofReal C := Finset.prod_le_prod fun i _ => hC _
    _ = _ := by simp

theorem FreeBridgeBoundStatement_holds : SFLean.Full.Slabs.FreeBridgeBoundStatement := by
  constructor
  · intro N L a _ s
    obtain ⟨C, _, hC⟩ := PATH009.GaussianLatticeBoundStatement_holds L s
    have hf : ENNReal.ofReal C ^ N ≠ ⊤ :=
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
    refine ⟨(ENNReal.ofReal C ^ N).toNNReal, fun Y Z => ?_⟩
    rw [ENNReal.coe_toNNReal hf]
    exact torusBridge_mass_bound N L s C hC _ _
  · intro N L a Ω x₀ _ s
    have hf := PATH005.endpoint_weight_ne_top N s 0 0
    refine ⟨(endpointWeight N s 0 0).toNNReal, fun Y Z => ?_⟩
    rw [ENNReal.coe_toNNReal hf]
    exact PATH005.euclidean_bridge_le N s Y Z univ

theorem kernelMass_ne_top {N : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] (G : Gas N X) (s : Duration)
    (hb : ∀ Y Z, G.bridge s Y Z univ ≠ ⊤) (c : Config N X × Config N X) :
    kernelMass G s c ≠ ⊤ := by
  unfold kernelMass rawSlab
  rw [Measure.smul_apply, smul_eq_mul]
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero N)
  · rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro π _
    have ht : Measurable (fun x : SlabPath N X =>
        ((⟨π, π.bijective⟩ : PermCode N), x)) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply ht MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
    exact ne_top_of_le_ne_top (hb _ _) (measure_mono (subset_univ _))

theorem RawSlabFiniteNodeStatement_holds :
    SFLean.Full.Slabs.RawSlabFiniteNodeStatement := by
  intro hb
  constructor
  · intro N L a h s c
    obtain ⟨C, hC⟩ := hb.1 N L a h s
    exact kernelMass_ne_top _ s (fun Y Z =>
      ne_top_of_le_ne_top ENNReal.coe_ne_top (hC Y Z)) c
  · intro N L a Ω x₀ h s c
    obtain ⟨C, hC⟩ := hb.2 N L a Ω x₀ h s
    exact kernelMass_ne_top _ s (fun Y Z =>
      ne_top_of_le_ne_top ENNReal.coe_ne_top (hC Y Z)) c

theorem RawSlabFiniteStatement_holds : SFLean.Full.Slabs.RawSlabFiniteStatement :=
  RawSlabFiniteNodeStatement_holds FreeBridgeBoundStatement_holds

end SFLean.Full.W.SLW032
