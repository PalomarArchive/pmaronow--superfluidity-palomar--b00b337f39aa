module

public import SFLean.W.LNX003.SegmentBound

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LNX003

open SFLean.Full.Defs.Paths

theorem sector_particle_observable_memLp
    (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration)
    (hbΩ : Bornology.IsBounded Ω) (π : Equiv.Perm (Fin N)) (i : Fin N)
    (F : C(Time, R3) → R3) (hF : Measurable F) (C : ℝ)
    (hC : ∀ X Y : R3, (∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2)
      ∂singleBridge β X Y) ≤ ENNReal.ofReal C) :
    MemLp (fun s : ContainerSample N => F (containerParticlePath N s.2 i))
      2 (containerSectorLaw N L a Ω β π) := by
  have hm : Measurable (fun s : ContainerSample N => F (containerParticlePath N s.2 i)) :=
    hF.comp ((SFLean.Full.W.PATH006.continuous_particle N i).measurable.comp measurable_snd)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable
    (hm.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ (fun _ => sq_nonneg _))).mp
  apply ne_of_lt
  unfold containerSectorLaw
  apply SFLean.Full.W.PATH006.lintegral_bind_lt_top_of_bound _ _
    (SFLean.Full.W.PATH006.measurable_sector_kernel N β π).aemeasurable _
    (SFLean.Full.W.PATH006.densityBound N β * ENNReal.ofReal C)
    (ENNReal.mul_ne_top (SFLean.Full.W.PATH006.densityBound_ne_top N β) ENNReal.ofReal_ne_top)
    (SFLean.Full.W.PATH006.finite_start_mass N L a Ω hbΩ)
  apply ae_of_all
  intro X
  rw [lintegral_map ((hm.norm.pow_const 2).ennreal_ofReal) measurable_prodMk_left]
  rw [euclideanBridge, lintegral_smul_measure]
  rw [SFLean.Full.W.PATH006.particle_lintegral N β X (fun j => X (π j)) i _
    ((hF.norm.pow_const 2).ennreal_ofReal)]
  exact mul_le_mul' (SFLean.Full.W.PATH006.endpointWeight_le N β X _) (hC _ _)

theorem container_particle_observable_memLp
    (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration)
    (hbΩ : Bornology.IsBounded Ω) (hZ : containerPartition N L a Ω β ≠ 0)
    (i : Fin N) (F : C(Time, R3) → R3) (hF : Measurable F) (C : ℝ)
    (hC : ∀ X Y : R3, (∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2)
      ∂singleBridge β X Y) ≤ ENNReal.ofReal C) :
    MemLp (fun s : ContainerSample N => F (containerParticlePath N s.2 i))
      2 (containerBose N L a Ω β) := by
  apply MemLp.smul_measure _ (ENNReal.inv_ne_top.mpr hZ)
  apply MemLp.smul_measure _ (ENNReal.inv_ne_top.mpr (by positivity))
  apply MemLp.mono_measure Measure.restrict_le_self
  apply SFLean.Full.W.PATH006.memLp_two_sum_measure _ _
    (hF.comp ((SFLean.Full.W.PATH006.continuous_particle N i).measurable.comp measurable_snd))
  intro π
  exact sector_particle_observable_memLp N L a Ω β hbΩ π i F hF C hC

theorem ae_container_survives
    (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration) (hΩ : IsOpen Ω) :
    ∀ᵐ s ∂containerBose N L a Ω β, s.2 ∈ containerSurvives N L a Ω := by
  apply Measure.ae_smul_measure
  apply Measure.ae_smul_measure
  exact ae_restrict_mem (((SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2
    N L a Ω hΩ).2.measurableSet).preimage measurable_snd)

def slabEnd (β δ : Duration) (hδ : δ.val < β.val) : Time :=
  ⟨δ.val / β.val, (div_pos δ.property β.property).le, (div_lt_one β.property).2 hδ |>.le⟩

theorem sliceTime_eq_segmentTime (β δ : Duration) (hδ : δ.val < β.val) (s : Time) :
    NCRI.sliceTime β δ s = Area.segmentTime zeroTime (slabEnd β δ hδ) s := by
  have hr : 0 ≤ δ.val / β.val := (div_pos δ.property β.property).le
  have hr1 : δ.val / β.val ≤ 1 := ((div_lt_one β.property).2 hδ).le
  have hlo : 0 ≤ δ.val / β.val * s.val := mul_nonneg hr s.property.1
  have hhi : δ.val / β.val * s.val ≤ 1 :=
    (mul_le_mul_of_nonneg_left s.property.2 hr).trans (by simpa using hr1)
  apply Subtype.ext
  simp only [NCRI.sliceTime, NCRI.clampTime, Area.segmentTime, slabEnd,
    zeroTime, mul_zero, zero_add]
  rw [max_eq_right hlo, min_eq_right hhi, mul_comm]

theorem measurable_slicePath (β δ : Duration) (N : ℕ) :
    Measurable (NCRI.slicePath β δ : ContainerPath N → ContainerPath N) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => p.1 (NCRI.sliceTime β δ p.2))
  unfold NCRI.sliceTime NCRI.clampTime
  fun_prop

theorem slice_particle (β δ : Duration) (hδ : δ.val < β.val)
    {N : ℕ} (x : ContainerPath N) (i : Fin N) :
    containerParticlePath N (NCRI.slicePath β δ x) i =
      Area.segment zeroTime (slabEnd β δ hδ) (containerParticlePath N x i) := by
  apply ContinuousMap.ext
  intro s
  change x (NCRI.sliceTime β δ s) i = x (Area.segmentTime zeroTime (slabEnd β δ hδ) s) i
  rw [sliceTime_eq_segmentTime]

theorem measurable_slabArea (N : ℕ) : Measurable (@NCRI.slabArea N) := by
  unfold NCRI.slabArea NCRI.bridgeArea
  apply Finset.measurable_sum
  intro i _
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).measurable.comp
    ((area_borel 0).1.comp (SFLean.Full.W.PATH006.continuous_particle N i).measurable)

theorem SlabL2Statement_holds : SFLean.Full.NCRI.SlabL2Statement := by
  intro Ω N L a T δ hΩ hN ha hne hδ
  let β := NCRI.beta T
  have hδβ : δ.val < β.val := hδ
  let v := slabEnd β δ hδβ
  have hv : zeroTime.val < v.val := div_pos δ.property β.property
  obtain ⟨R, hR, _, hend⟩ := SFLean.Full.W.PATH006.endpoint_radius L Ω 0 hΩ.2.1
  obtain ⟨C, _, hC⟩ := boundedArea_segment_bound β zeroTime v hv R hR
  have hz : containerPartition N L a Ω β ≠ 0 :=
    (container_mass_bounds Ω N L a T hΩ hN ha hne).1
  let F : C(Time, R3) → R3 := fun x => boundedArea R (Area.segment zeroTime v x)
  have hF : Measurable F := (measurable_boundedArea R).comp
    (SFLean.Full.W.ARW008.segment_continuous zeroTime v).measurable
  have hi (i : Fin N) :
      MemLp (fun s : ContainerSample N =>
        singleArea 0 (containerParticlePath N (NCRI.slicePath β δ s.2) i))
        2 (containerBose N L a Ω β) := by
    have hm := container_particle_observable_memLp N L a Ω β hΩ.2.1 hz i F hF C hC
    apply (memLp_congr_ae ?_).mp hm
    filter_upwards [ae_container_survives N L a Ω β hΩ.1] with s hs
    have hb : Area.segment zeroTime v (containerParticlePath N s.2 i) ∈
        boundedEndpoints R := by
      constructor
      · change ‖s.2 (Area.segmentTime zeroTime v zeroTime) i‖ ≤ R
        exact hend _ ((hs _).1 i)
      · change ‖s.2 (Area.segmentTime zeroTime v oneTime) i‖ ≤ R
        exact hend _ ((hs _).1 i)
    dsimp only [F]
    rw [boundedArea, Set.indicator_of_mem hb, slice_particle β δ hδβ]
  have hsum : MemLp (fun s : ContainerSample N =>
      ∑ i : Fin N, singleArea 0 (containerParticlePath N (NCRI.slicePath β δ s.2) i))
      2 (containerBose N L a Ω β) := memLp_finsetSum Finset.univ (fun i _ => hi i)
  have hscalar : MemLp (fun s : ContainerSample N => NCRI.slabArea (NCRI.slicePath β δ s.2))
      2 (containerBose N L a Ω β) := by
    simpa only [NCRI.slabArea, NCRI.bridgeArea, NCRI.particle, WithLp.ofLp_sum,
      Finset.sum_apply] using
      hsum.eval_piLp (2 : Fin 3)
  exact (memLp_map_measure_iff (g := @NCRI.slabArea N)
    (f := fun s : ContainerSample N => NCRI.slicePath β δ s.2)
    (measurable_slabArea N).aestronglyMeasurable
    ((measurable_slicePath β δ N).comp measurable_snd).aemeasurable).mpr hscalar

end SFLean.Full.W.LNX003
