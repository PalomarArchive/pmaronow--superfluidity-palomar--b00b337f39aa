module

public import SFLean.Full.Contrib.RESID309.Coordinates
public import SFLean.W.RESID309.HeatBounds
public import SFLean.W.CMM07.Core
public import SFLean.W.MGX030.Compression

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.RESID309
open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich
open SFLean.Full.Operators SFLean.Full.Contrib.RESID309

def regularizedPair (a : Contrib.CMM.Application)
    (σ : Assignment a.q.N (a.nstar + 1))
    (z w : SectorJet (d := 3) a.geometry σ) : ℂ :=
  F2SAN001.sectorJetPair a.geometry 3 σ z w +
    ((1 - sectorGap a.geometry σ : ℝ) : ℂ) * inner ℂ (z none) (w none)

theorem regularizedPair_laws (a : Contrib.CMM.Application)
    (σ : Assignment a.q.N (a.nstar + 1)) (D : Set (SectorJet (d := 3) a.geometry σ)) :
    FormPairLaws D (regularizedPair a σ) (regularizedValue a σ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z _
    simp only [regularizedPair, regularizedValue, F2SAN001.sectorJetPair_self,
      inner_self_eq_norm_sq_to_K, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow]
    rfl
  · intro z _ w _
    simp only [regularizedPair, map_add, map_mul,
      Complex.star_def, Complex.conj_ofReal]
    rw [F2SAN001.sectorJetPair_conj a.geometry 3 σ z w]
    rw [← inner_conj_symm]
    rfl
  · intro z _ w _ v _
    simp only [regularizedPair, F2SAN001.sectorJetPair_add_right, PiLp.add_apply,
      inner_add_right, mul_add]
    ring
  · intro c z _ w _
    simp only [regularizedPair, F2SAN001.sectorJetPair_smul_right, PiLp.smul_apply,
      inner_smul_right]
    ring

theorem regularizedValue_nonneg (a : Contrib.CMM.Application)
    (σ : Assignment a.q.N (a.nstar + 1)) (z : SectorJet (d := 3) a.geometry σ) :
    0 ≤ regularizedValue a σ z :=
  (F2SAN001.sectorJet_shift_bounds a.geometry 3 (by norm_num) σ z).1

theorem native_heatSum_finite_of_coordinates
    (h : NativeFiniteCoordinateStatement) (a : Contrib.CMM.Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : ℝ) (ht : 0 < t) :
    heatSum scalar (closure (sectorSmoothCore a.geometry (pathCharts a) σ))
      (regularizedValue a σ) t ≠ ⊤ := by
  obtain ⟨C, hC, hF⟩ := h a ha σ
  exact heatSum_finite_of_coordinates (Fix.Reuse.OPW064.scalarMap
    (H := SectorSpace a.geometry σ) (ι := Fin a.q.N × Fin 3)) _ _
    (CMM07.native_core_scalar_injective a ha σ)
    (fun z _ => regularizedValue_nonneg a σ z)
    (show 0 < 3 * a.q.N by have := ha.2.1.2.1; omega) hC hF ht

theorem weak_energy_readout (a : Contrib.CMM.Application)
    (σ : Assignment a.q.N (a.nstar + 1))
    {I : Type} (u : I → SectorJet (d := 3) a.geometry σ) (E : I → ℝ)
    (hu : ∀ i, u i ∈ closure (sectorSmoothCore a.geometry (pathCharts a) σ))
    (ho : Orthonormal ℂ (fun i => u i none))
    (hw : ∀ i z, z ∈ closure (sectorSmoothCore a.geometry (pathCharts a) σ) →
      F2SAN001.sectorJetPair a.geometry 3 σ z (u i) =
        (E i : ℂ) * inner ℂ (z none) (u i none)) (i : I) :
    F2SAN001.sectorJetValue a.geometry 3 σ (u i) = E i := by
  classical
  have he := hw i (u i) (hu i)
  have hn : inner ℂ (u i none) (u i none) = 1 := by
    simpa only [ite_true] using orthonormal_iff_ite.mp ho i i
  rw [F2SAN001.sectorJetPair_self, hn, mul_one] at he
  exact Complex.ofReal_injective he

theorem NativeWeakHeatSummabilityStatement_of_finiteCoordinates
    (h : NativeFiniteCoordinateStatement) :
    Contrib.CMM07.NativeWeakHeatSummabilityStatement := by
  intro a ha σ I u E hu ho hw t ht
  let Q := F2SAN001.sectorClosedJets a.geometry (pathCharts a) σ
  let v : I → Q := fun i => ⟨u i, hu i⟩
  have htrace := MGX030.orthonormal_tsum_heat_le_partition Q
    (regularizedPair_laws a σ (Q : Set _)) v ho t⁻¹ (inv_pos.mpr ht)
  change (∑' i, ENNReal.ofReal (Real.exp (-regularizedValue a σ (u i) / t⁻¹))) ≤
    heatSum scalar (closure (sectorSmoothCore a.geometry (pathCharts a) σ))
      (regularizedValue a σ) (t⁻¹)⁻¹ at htrace
  have hf : (∑' i, ENNReal.ofReal (Real.exp (-regularizedValue a σ (u i) / t⁻¹))) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (native_heatSum_finite_of_coordinates h a ha σ t ht)
    simpa only [inv_inv] using htrace
  have hs : Summable (fun i => Real.exp (-t * (E i + (1 - sectorGap a.geometry σ)))) := by
    have hh := ENNReal.summable_toReal hf
    simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), regularizedValue,
      weak_energy_readout a σ u E hu ho hw, ho.norm_eq_one, one_pow, mul_one,
      div_inv_eq_mul] at hh
    simpa only [neg_mul, mul_comm t] using hh
  have hid (i : I) : Real.exp (-t * E i) =
      Real.exp (t * (1 - sectorGap a.geometry σ)) *
        Real.exp (-t * (E i + (1 - sectorGap a.geometry σ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simpa only [← hid] using hs.mul_left (Real.exp (t * (1 - sectorGap a.geometry σ)))

end SFLean.Full.W.RESID309
