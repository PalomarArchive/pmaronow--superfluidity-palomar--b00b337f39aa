module

public import SFLean.W.CC01.SResp.Density
public import SFLean.Full.Contrib.CC01.NCRI.Operators
public import SFLean.W.MGX091.Diagonal
public import SFLean.W.MGX091.Inertia
public import SFLean.W.LNX055.Normalizer

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.SResp
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Magnetic hiding R3

theorem allowed_eq (g : Gas) :
    Paths.containerAllowed g.N Fix2.OP.unitLength g.exclusion (container g) =
      Paths.containerAllowed g.N g.L g.exclusion g.shape := by
  simp [Paths.containerAllowed, Paths.dilatedContainer, Fix2.OP.unitLength,
    one_smul, container, dilate]

theorem raw_law_eq (g : Gas) :
    Fix2.OP.containerLoopLaw g.N (container g) g.exclusion g.temperature =
      Paths.rawContainerBose g.N g.L g.exclusion g.shape (beta g) := by
  simp only [Fix2.OP.containerLoopLaw, Paths.rawContainerBose, Paths.containerSectorLaw,
    survival_eq, allowed_eq]
  rfl

theorem partition_mass (hDiagonal : Fix2.OP.ContainerDiagonalTraceStatementV2)
    (g : Gas) (hg : ValidGas g) :
    Paths.containerPartition g.N g.L g.exclusion g.shape (beta g) = kineticPartition g := by
  have h := Fix2.OP.containerBoseMassIdentityFromV2 hDiagonal
    F2OP010.containerLoopDisintegration g.N (by have := hg.1; omega)
    (container g) g.exclusion g.temperature (MGX031.container_open hg)
    (MGX031.container_bounded hg) hg.2.1 (MGX031.container_nonempty hg) 0 0
  rw [raw_law_eq] at h
  simpa only [containerPartition, partition, rotating_zero, kineticPartition,
    Paths.containerPartition, gasDomain] using h.symm

theorem gas_probability (g : Gas) (hg : ValidGas g) : IsProbabilityMeasure (gasLaw g) :=
  (LNX055.NormalizerStatement_holds g.shape g.L g.exclusion g.N g.temperature
    ⟨hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1⟩ hg.1 hg.2.1 hg.2.2.2.2.2).2.2

/-- Every bounded symmetric position observable has the same Gibbs marginal at every time. -/
theorem equal_time (hfk : Fix2.OP.ContainerHeatKernelStatementV2)
    (hDiagonal : Fix2.OP.ContainerDiagonalTraceStatementV2)
    (g : Gas) (hg : ValidGas g) (b : Ambient g.N → ℝ) (hb : Measurable b)
    (hbound : ∃ C : ℝ, ∀ X, |b X| ≤ C)
    (hperm : ∀ (σ : Equiv.Perm (Fin g.N)) X, b (ambientPermute σ X) = b X)
    (t : Paths.Time) :
    Integrable (fun s => b (startAmbient (s.2 t))) (gasLaw g) ∧
    (∫ s, b (startAmbient (s.2 t)) ∂gasLaw g) =
      gibbsExpectation (ambientLaw g.N) (gasDomain g) kinetic kineticPair g.temperature b := by
  let := gas_probability g hg
  have hm (u : Paths.Time) : Measurable (fun s : Paths.ContainerSample g.N =>
      b (startAmbient (s.2 u))) :=
    hb.comp ((MGX091.continuous_startAmbient g.N).measurable.comp
      ((ContinuousMap.measurable_eval u).comp measurable_snd))
  obtain ⟨C, hC⟩ := hbound
  have hi (u : Paths.Time) : Integrable (fun s => b (startAmbient (s.2 u))) (gasLaw g) :=
    Integrable.of_bound (hm u).aestronglyMeasurable C (Eventually.of_forall fun s => hC _)
  refine ⟨hi t, ?_⟩
  have hw := multiplication_trace hfk g hg b hb ⟨C, hC⟩ hperm
  have hz := (MGX122.N19ContainerSpectrumStatement_holds g hg).2.1
  have hn : (Paths.containerPartition g.N g.L g.exclusion g.shape (beta g)).toReal =
      (rotatingPartition g 0 0).toReal := by
    rw [partition_mass hDiagonal g hg, MGX122.rotating_partition_zero]
  have hZ : (rotatingPartition g 0 0).toReal ≠ 0 := by
    rw [MGX122.rotating_partition_zero]
    exact ENNReal.toReal_ne_zero.mpr hz
  have hbefore (u : Paths.Time) (hu : u.val < 1) :
      (∫ s, b (startAmbient (s.2 u)) ∂gasLaw g) =
        gibbsExpectation (ambientLaw g.N) (gasDomain g) kinetic kineticPair g.temperature b := by
    let f : Paths.Start g.N → ℝ := fun X => b (startAmbient X)
    have hf : Measurable f := hb.comp (MGX091.continuous_startAmbient g.N).measurable
    have heval : Measurable (fun s : Paths.ContainerSample g.N => s.2 u) :=
      (ContinuousMap.measurable_eval u).comp measurable_snd
    rw [← integral_map heval.aemeasurable hf.aestronglyMeasurable]
    change (∫ X, f X ∂(Paths.containerBose g.N g.L g.exclusion g.shape (beta g)).map
      (fun s => s.2 u)) = _
    rw [MGX091.normalized_marginal_before_one g.N g.L g.exclusion g.shape hg.2.2.1
      (beta g) u hu, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
        (MGX091.measurable_diagonalWeight g.N g.L g.exclusion g.shape hg.2.2.1 (beta g))
        (ae_of_all _ fun X => (MGX091.diagonalWeight_ne_top
          g.N g.L g.exclusion g.shape (beta g) X).lt_top)]
    simp_rw [smul_eq_mul, MGX091.diagonal_real g hg]
    have hint : (∫ X in Paths.containerAllowed g.N g.L g.exclusion g.shape,
        (containerSymKernel g 0 0 false (beta g) X X).re * f X
          ∂Paths.configurationLebesgue g.N) = (rotatingPartition g 0 0).toReal *
        gibbsExpectation (ambientLaw g.N) (gasDomain g) kinetic kineticPair g.temperature b := by
      simpa only [f, mul_comm] using hw.2
    rw [hint, ENNReal.toReal_inv, hn, inv_mul_cancel_left₀ hZ]
  by_cases ht : t.val < 1
  · exact hbefore t ht
  · have ht1 : t = Paths.oneTime := Subtype.ext
      (le_antisymm t.property.2 (le_of_not_gt ht))
    have he : (fun s => b (startAmbient (s.2 Paths.oneTime))) =ᵐ[gasLaw g]
        fun s => b (startAmbient (s.2 Paths.zeroTime)) := by
      filter_upwards [MGX091.ae_closed g.N g.L g.exclusion g.shape (beta g)] with s hs
      let σ : Equiv.Perm (Fin g.N) := Equiv.ofBijective s.1.val s.1.property
      have hp : startAmbient (s.2 Paths.oneTime) =
          ambientPermute σ (startAmbient (s.2 Paths.zeroTime)) := by
        ext d
        exact congrArg (fun z : R3 => z d.2) (hs d.1)
      rw [hp, hperm]
    rw [ht1, integral_congr_ae he]
    exact hbefore Paths.zeroTime (by norm_num [Paths.zeroTime])

theorem radius_permutation (g : Gas) (n center : R3)
    (σ : Equiv.Perm (Fin g.N)) (X : Ambient g.N) :
    radiusObservable g.N (container g) g.exclusion n center (ambientPermute σ X) =
      radiusObservable g.N (container g) g.exclusion n center X := by
  classical
  have hD : ambientPermute σ X ∈ containerAllowed g.N (container g) g.exclusion ↔
      X ∈ containerAllowed g.N (container g) g.exclusion := by
    rw [MGX091.ambient_domain, MGX091.ambient_domain]
    exact Set.ext_iff.mp (SLW041.containerAllowed_permutation_preimage
      g.N g.L g.exclusion g.shape σ) (ambientStart X)
  by_cases hX : X ∈ containerAllowed g.N (container g) g.exclusion
  · simp only [radiusObservable, indicator_of_mem hX, indicator_of_mem (hD.mpr hX),
      radiusSquared]
    exact Equiv.sum_comp σ (fun k => ‖cross3 n (position X k - center)‖ ^ 2)
  · simp only [radiusObservable, indicator_of_notMem hX,
      indicator_of_notMem (mt hD.mp hX)]

theorem radius_bound (g : Gas) (hg : ValidGas g) (n center : R3) (hn : ‖n‖ = 1) :
    ∃ C : ℝ, ∀ X, |radiusObservable g.N (container g) g.exclusion n center X| ≤ C := by
  obtain ⟨R, hR⟩ := (MGX031.container_bounded hg).exists_norm_le
  let S := max (R + ‖center‖) 0
  have hS : 0 ≤ S := le_max_right _ _
  have hUS : ∀ x ∈ container g, ‖x - center‖ ≤ S := by
    intro x hx
    have hmax : R + ‖center‖ ≤ S := le_max_left _ _
    linarith [norm_sub_le x center, hR x hx]
  refine ⟨g.N * S ^ 2, fun X => ?_⟩
  obtain ⟨hlo, hhi⟩ := OPW030.RadiusObservableBoundStatement_holds
    g.N (container g) g.exclusion n center S hS hn hUS X
  rwa [abs_of_nonneg hlo]

/-- The time-integrated squared axis distance has the physical classical-inertia mean. -/
theorem integrated_radius (hfk : Fix2.OP.ContainerHeatKernelStatementV2)
    (hDiagonal : Fix2.OP.ContainerDiagonalTraceStatementV2)
    (g : Gas) (hg : ValidGas g) (n center : R3) (hn : ‖n‖ = 1) :
    Integrable (Fix2.OP.radiusTime g.N g.temperature n center) (gasLaw g) ∧
    (∫ s, Fix2.OP.radiusTime g.N g.temperature n center s ∂gasLaw g) =
      2 * g.temperature.val⁻¹ * classicalInertia g.N (container g) g.exclusion
        g.temperature n center := by
  let := gas_probability g hg
  let : IsProbabilityMeasure Fix2.OP.timeLaw := ⟨FOX007.timeLaw_mass⟩
  let b := radiusObservable g.N (container g) g.exclusion n center
  have hb : Measurable b := OPW030.RadiusObservableMeasurableStatement_holds
    g.N (container g) g.exclusion n center (MGX031.container_open hg)
  obtain ⟨C, hC⟩ := radius_bound g hg n center hn
  have hm := equal_time hfk hDiagonal g hg b hb ⟨C, hC⟩ (radius_permutation g n center)
  let f : Paths.Time × Paths.ContainerSample g.N → ℝ :=
    fun z => b (startAmbient (z.2.2 z.1))
  have hf : Measurable f := hb.comp
    ((MGX091.continuous_startAmbient g.N).comp (by fun_prop)).measurable
  have hi : Integrable f (Fix2.OP.timeLaw.prod (gasLaw g)) :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun z => hC _)
  have he : Fix2.OP.radiusTime g.N g.temperature n center =ᵐ[gasLaw g]
      fun s => g.temperature.val⁻¹ * ∫ t, f (t, s) ∂Fix2.OP.timeLaw := by
    filter_upwards [MGX091.ae_survives g.N g.L g.exclusion g.shape hg.2.2.1 (beta g)]
      with s hs
    unfold Fix2.OP.radiusTime
    congr 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    have hD := (MGX091.start_domain g (s.2 t)).mpr (hs t)
    simp only [f, b, radiusObservable, indicator_of_mem hD,
      radiusSquared, MGX091.position_startAmbient, Fix2.OP.radiusIntegrand]
  refine ⟨(hi.integral_prod_right.const_mul g.temperature.val⁻¹).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, ← integral_integral_swap hi]
  change g.temperature.val⁻¹ * (∫ t, ∫ s, b (startAmbient (s.2 t))
    ∂gasLaw g ∂Fix2.OP.timeLaw) = _
  simp_rw [(hm _).2]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul, classicalInertia, b, gasDomain]
  ring

end SFLean.Full.W.CC01.SResp
