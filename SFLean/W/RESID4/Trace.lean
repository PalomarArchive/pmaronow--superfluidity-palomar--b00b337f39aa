module

public import SFLean.W.RESID4.NativeAdapters
public import SFLean.W.RESID317.Heat
public import SFLean.W.RESID323.All
public import SFLean.W.RESID219.Comparison
public import SFLean.W.RESID219.Closure

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID4
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.DEDUP02

 theorem ContainerTensorHeatStatement_holds : ContainerTensorHeatStatement :=
  RESID219.ContainerTensorHeatStatement_of_coordinates
    (RESID219.ProductCoordinateExpansionStatement_of_core
      RESID323.CoreProductCoordinatesStatement_holds)

 theorem freeContainerHeat_one_ne_top (U : Set Point)
    (hU : geometryValid (.container U)) (T : ℝ) (hT : 0 < T) :
    freeContainerHeat U 1 T ≠ ⊤ := by
  let p : Parameters := ⟨.container U, 1, 1, T⟩
  have hp : parametersValid p := parametersValid_of_geometry p hU (by norm_num) (by norm_num) hT
  obtain ⟨u, hu, hn⟩ := RESID219.container_one_nonzero U hU
  have hnonzero : nonzeroSector p.geometry (radius p) p.N := by
    refine ⟨u, ?_, hn⟩
    change u ∈ formDomain (.container U) (radius p) 1 univ true
    rw [DEDUP02.oneParticle_formDomain_eq]
    rwa [DEDUP02.oneParticle_formDomain_eq] at hu
  have hh := RESID317.zeroField_partition_ne_top p hp hnonzero T hT
  change (∑' k, heatWeight T (spectralLevel (.container U) (radius p) 1
    (fun _ => 0) k)) ≠ ⊤ at hh
  unfold spectralLevel at hh
  rw [show (fieldEnergy (fun _ => 0) : Jet (.container U) 1 → ℝ) = kinetic from
    funext fun u => RESID219.fieldEnergy_zero u] at hh
  simpa only [freeContainerHeat, DEDUP02.oneParticle_formDomain_eq] using hh

 theorem freeContainerHeat_ne_top (U : Set Point)
    (hU : geometryValid (.container U)) (j : ℕ) (hj : 0 < j)
    (T : ℝ) (hT : 0 < T) : freeContainerHeat U j T ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top (freeContainerHeat_one_ne_top U hU T hT))
    (ContainerTensorHeatStatement_holds U hU j hj T hT)

 theorem labelled_container_domain_subset_free (U : Set Point) (r : ℝ) (j : ℕ) :
    formDomain (.container U) r j univ false ⊆ formDomain (.container U) (-1) j univ false := by
  apply closure_mono
  rintro u ⟨f, hf, hp, hc, hs, hb, hfl, hfd, hu⟩
  refine ⟨f, hf, hp, hc, ?_, hb, hfl, hfd, hu⟩
  intro X hX
  refine ⟨(hs hX).1, ?_⟩
  intro i k _
  change (-1 : ℝ) < Real.sqrt _
  linarith [Real.sqrt_nonneg (∑ c : Fin 3, (X i c - X k c)^2)]

 theorem RESID330_ContainerLabelledHeatTraceSummabilityStatement_holds :
    SFLean.Full.Contrib.RESID330.ContainerLabelledHeatTraceSummabilityStatement := by
  intro U hU r j W hr hj hW a v hf t ht
  obtain ⟨M, _, hM⟩ := hW.2
  let T := t⁻¹
  have hT : 0 < T := inv_pos.mpr ht
  have hb := DEDUP02.field_heat_le (formDomain (.container U) r j univ false)
    hW (fun x => (hM x).2) hT
  have hfree := DEDUP02.heatSum_mono_domain
    (labelled_container_domain_subset_free U r j) kinetic hT
  have hfinite : (∑' k, heatWeight T
      (minmaxOn (formDomain (.container U) r j univ false) (fieldEnergy W) k)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (hb.trans (mul_le_mul_right hfree _))
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (freeContainerHeat_ne_top U hU j hj T hT)
  have heq (k : ℕ) : heatWeight T
      (minmaxOn (formDomain (.container U) r j univ false) (fieldEnergy W) k) =
        ENNReal.ofReal (Real.exp (-t*a k)) := by
    rw [RESID220.labelled_minmax hW hf.2.2.1 hf.2.2.2.1 hf.1 hf.2.2.2.2]
    simp only [heatWeight, EReal.coe_ne_top, EReal.coe_ne_bot, ite_false, EReal.toReal_coe,
      T, div_eq_mul_inv, inv_inv]
    congr 2
    ring
  simp_rw [heq] at hfinite
  have hs := (ENNReal.hasSum_toReal hfinite).summable
  simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hs

 theorem ContainerHeatTraceStatement_holds :
    SFLean.Full.Contrib.RESID4.ContainerHeatTraceStatement :=
  RESID330_ContainerLabelledHeatTraceSummabilityStatement_holds

 theorem RESID330_LabelledHeatTraceSummabilityStatement_holds :
    SFLean.Full.Contrib.RESID330.LabelledHeatTraceSummabilityStatement :=
  LabelledHeatTraceSummabilityStatement_of_ContainerHeatTraceStatement ContainerHeatTraceStatement_holds

end SFLean.Full.W.RESID4
