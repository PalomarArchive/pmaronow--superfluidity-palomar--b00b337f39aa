module

public import SFLean.W.CC01.Amp.Physical
public import SFLean.Full.Contrib.CC01.NCRI.Amplification

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.CC01.Amp
open SFLean.Full.NCRI
open SFLean.Full.Slabs hiding slabLaw clampTime

theorem standing (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (hΩ : geometric Ω) (hN : 1 ≤ N) (ha : 0 < a)
    (hcfg : (configuration Ω N L a).Nonempty) : ContainerStanding N L a Ω :=
  ⟨hN, ha, hΩ.1, hΩ.2.1, hΩ.2.2, hcfg⟩

def kernelMeasurable (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (hs : ContainerStanding N L a Ω) : SlabKernelMeasurable (containerGas N L a Ω 0) :=
  ((normalize_kernel_node SFLean.Full.W.SLW032.RawSlabMeasurableStatement_holds
    SFLean.Full.W.SLW032.RawSlabFiniteStatement_holds).2 N L a Ω 0 hs).1

def physicalData (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (δ : Duration) (hs : ContainerStanding N L a Ω) :=
  oneSlabData (containerGas N L a Ω 0) (kernelMeasurable Ω N L a hs) (beta T) δ e3
    (ProbabilityTheory.Kernel.const _ (Measure.dirac ()))

theorem physicalData_inputs (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (δ : Duration) (hs : ContainerStanding N L a Ω)
    (hδ : δ.val < T.val⁻¹) : SFLean.Variance.OneSlabInputs (physicalData Ω N L a T δ hs) :=
  physical_inputs.2 N L a Ω 0 hs _ (beta T) δ hδ e3 Unit _ inferInstance

theorem scalarPiece_eq_slabArea (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (d : Slab N R3) : scalarPiece (containerGas N L a Ω 0) e3 d = slabArea d.2 := by
  simp [scalarPiece, containerGas, SFLean.Full.Defs.Paths.area, e3,
    EuclideanSpace.inner_single_left, slabArea, bridgeArea, particle, Finset.sum_apply]

theorem measurable_slice (N : ℕ) (β δ : Duration) :
    Measurable (slicePath β δ : ConfigurationPath N → ConfigurationPath N) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ConfigurationPath N × Time => p.1 (sliceTime β δ p.2))
  unfold sliceTime SFLean.Full.NCRI.clampTime
  fun_prop

theorem slice_first_of_joins (N : ℕ) (β δ : Duration) (hle : δ.val ≤ β.val)
    (p : Pieces N R3 β δ) (x : ConfigurationPath N) (hj : Joins β δ p x) :
    slicePath β δ x = (p (fullIndex β δ ⟨0, by
      have := (schedule β δ hle).1
      omega⟩)).2 := by
  have hn := (schedule β δ hle).1
  let j : Fin (fullCount β δ) := ⟨0, by omega⟩
  have hd := (schedule β δ hle).2.2.2.2.1 j
  apply ContinuousMap.ext
  intro u
  funext i
  have ht : sliceTime β δ u = globalTime β δ (fullIndex β δ j) u := by
    apply Subtype.ext
    have hu : 0 ≤ δ.val / β.val * u.val := mul_nonneg (div_nonneg δ.property.le β.property.le) u.property.1
    have hu1 : δ.val / β.val * u.val ≤ 1 :=
      (mul_le_of_le_one_right (div_nonneg δ.property.le β.property.le) u.property.2).trans
        ((div_le_one β.property).mpr hle)
    have hp : prefixDuration β δ (fullIndex β δ j) = 0 := by
      simp [prefixDuration, fullIndex, j]
    change min 1 (max 0 (δ.val / β.val * u.val)) =
      max 0 (min 1 ((prefixDuration β δ (fullIndex β δ j) +
        (slabDuration β δ (fullIndex β δ j)).val * u.val) / β.val))
    rw [hp, hd, zero_add, ← div_mul_eq_mul_div]
    simp [max_eq_right hu, min_eq_right hu1]
  change x (sliceTime β δ u) i = _
  rw [ht, hj]
  simp [prefixPermutation, fullIndex, j]

/-- The first native slab is exactly the path marginal of the decomposed slab law. -/
theorem native_slab_marginal (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (δ : Duration) (hs : ContainerStanding N L a Ω)
    (hδ : δ.val < T.val⁻¹) :
    (oneSlabLaw (containerGas N L a Ω 0) (beta T) δ).map (fun z => z.2.2) =
      SFLean.Full.NCRI.slabLaw Ω N L a T δ := by
  let G := containerGas N L a Ω 0
  let β := beta T
  have hn := (schedule β δ hδ.le).1
  let j : Fin (fullCount β δ) := ⟨0, by omega⟩
  have hm := (assemble_full_marginal schedule
    SFLean.Full.W.SLX008.EverySlabMarginalStatement_holds).2 N L a Ω 0 hs β δ hδ j
  have he : (fun w : Decomposed N R3 β δ => slicePath β δ (Cat G β δ w).2) =ᵐ[
      decomposedLaw G β δ] (fun w => (fullPiece β δ j w).2) := by
    filter_upwards [SFLean.Full.W.SLW010.EndpointSupportStatement_holds.2
      N L a Ω 0 hs β δ hδ.le] with w hw
    exact slice_first_of_joins N β δ hδ.le w.2 _
      (SFLean.Full.W.SLW008.CatGluingStatement_holds N R3 G β δ hδ.le schedule w hw)
  have hcat := SFLean.Full.W.SLX007.cat_law.2 N L a Ω 0 hs β δ hδ.le
  rw [← hm, Measure.map_map (by fun_prop) (by
    exact ((measurable_pi_apply _).prodMk (measurable_pi_apply _)).comp
      measurable_fst |>.prodMk ((measurable_pi_apply _).comp measurable_snd))]
  change (decomposedLaw G β δ).map (fun w => (fullPiece β δ j w).2) = _
  rw [← Measure.map_congr he]
  change (decomposedLaw G β δ).map
    ((fun d : Slab N R3 => slicePath β δ d.2) ∘ Cat G β δ) = _
  have hcm : Measurable (Cat G β δ) :=
    SFLean.Full.W.SLW010.CatMeasurableStatement_holds.2 N L a Ω 0 hs β δ hδ.le
  calc
    _ = ((decomposedLaw G β δ).map (Cat G β δ)).map
        (fun d : Slab N R3 => slicePath β δ d.2) :=
      (Measure.map_map ((measurable_slice N β δ).comp measurable_snd) hcm).symm
    _ = _ := by rw [hcat]; rfl

end SFLean.Full.W.CC01.Amp
