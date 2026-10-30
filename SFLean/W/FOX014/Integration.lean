module

public import SFLean.Full.Operators.Fix.PhaseSplits
public import SFLean.W.SLW041.Loops
public import SFLean.W.OPW054.Rotation
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FOX014
open SFLean.Full.Operators SFLean.Full.Operators.Fix

theorem curry_preserving (N : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin N) (Fin 3) ℝ)
      (Measure.pi (fun _ : Fin N × Fin 3 => (MeasureTheory.volume : Measure ℝ)))
      (Measure.pi (fun _ : Fin N => Measure.pi
        (fun _ : Fin 3 => (MeasureTheory.volume : Measure ℝ)))) := by
  refine (show MeasurePreserving (MeasurableEquiv.curry (Fin N) (Fin 3) ℝ).symm _ _
    from ?_).symm
  refine ⟨(MeasurableEquiv.curry (Fin N) (Fin 3) ℝ).symm.measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (MeasurableEquiv.curry (Fin N) (Fin 3) ℝ).symm.measurable
    (MeasurableSet.univ_pi hs)]
  have he : (MeasurableEquiv.curry (Fin N) (Fin 3) ℝ).symm ⁻¹' univ.pi s =
      univ.pi (fun i => univ.pi (fun c => s (i,c))) := by
    ext f
    simp [MeasurableEquiv.curry, Equiv.curry]
  rw [he, Measure.pi_pi]
  simp only [Measure.pi_pi, Fintype.prod_prod_type]

theorem configurationStart_preserving (N : ℕ) :
    MeasurePreserving (@configurationStart N) (ambientLaw N)
      (SFLean.Full.Defs.Paths.configurationLebesgue N) := by
  have hamb : ambientLaw N = (MeasureTheory.volume : Measure (Ambient N)) :=
    (EuclideanSpace.basisFun (Direction N) ℝ).addHaar_eq_volume
  have hthree : SFLean.Full.Defs.Paths.euclideanLebesgue =
      (MeasureTheory.volume : Measure R3) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume
  rw [hamb, SFLean.Full.Defs.Paths.configurationLebesgue, hthree]
  exact (measurePreserving_pi _ _ (fun _ : Fin N =>
    PiLp.volume_preserving_toLp (Fin 3))).comp
    ((curry_preserving N).comp (PiLp.volume_preserving_ofLp (Direction N)))

def packConfiguration {N : ℕ} (Y : SFLean.Full.Defs.Paths.Start N) : Ambient N :=
  WithLp.toLp 2 (fun p => Y p.1 p.2)

def configurationEquiv (N : ℕ) : Ambient N ≃ᵐ SFLean.Full.Defs.Paths.Start N where
  toFun := configurationStart
  invFun := packConfiguration
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := by
    change Measurable (@configurationStart N)
    unfold configurationStart position
    fun_prop
  measurable_invFun := by
    change Measurable (@packConfiguration N)
    unfold packConfiguration
    fun_prop

theorem integral_bind_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {K : A → Measure B} (hK : Measurable K) {f : B → ℂ}
    (hf : Integrable f (μ.bind K)) :
    (∫ y, f y ∂μ.bind K) = ∫ x, ∫ y, f y ∂K x ∂μ := by
  let κ : ProbabilityTheory.Kernel A B := ⟨K, hK⟩
  exact ProbabilityTheory.Kernel.integral_comp (κ := ProbabilityTheory.Kernel.const Unit μ)
    (η := κ) (a := ()) hf

theorem integral_bind_integrable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {K : A → Measure B} (hK : Measurable K) {f : B → ℂ}
    (hf : Integrable f (μ.bind K)) :
    Integrable (fun x => ∫ y, f y ∂K x) μ := by
  let κ : ProbabilityTheory.Kernel A B := ⟨K, hK⟩
  exact MeasureTheory.Integrable.integral_comp
    (κ := ProbabilityTheory.Kernel.const Unit μ) (η := κ) (a := ()) hf

theorem loop_phase_integrable
    (hheat : ContainerHeatTraceStatement) (hmass : ContainerBoseMassIdentityStatementV2)
    (hmoment : ContainerRotationMomentStatementV2)
    (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ) (T : Temperature)
    (hopen : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (n center : R3) (hn : ‖n‖ = 1)
    (ω : ℝ) : Integrable (fun s => rotationPhase (projectedArea N n center s)
      (radiusTime N T n center s) ω) (containerLoopLaw N U a T) := by
  have hfinite : containerLoopLaw N U a T univ ≠ ⊤ := by
    rw [← hmass N hN U a T hopen hb ha hne n center]
    exact (hheat N hN U a hopen hb ha hne n center hn 0 T.val⁻¹
      (inv_pos.mpr T.property)).2.1
  let : IsFiniteMeasure (containerLoopLaw N U a T) := ⟨hfinite.lt_top⟩
  obtain ⟨harea, hradius, C, _, hC⟩ :=
    hmoment N hN U a T hopen hb ha hne n center hn
  apply Integrable.mono' (integrable_const (Real.exp (ω ^ 2 / 4 * C)))
    (SFLean.Full.W.OPW054.rotationPhase_aestronglyMeasurable
      harea.aestronglyMeasurable hradius.aestronglyMeasurable ω)
  filter_upwards [hC] with s hs
  rw [SFLean.Full.W.OPW054.rotationPhase_norm, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left hs.2 (by positivity)

theorem diagonal_slab_integral
    (hkernel : ContainerPhaseKernelIntegrabilityStatementV2)
    (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ) (T : Temperature)
    (hopen : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (n center : R3) (hn : ‖n‖ = 1)
    (ω : ℝ) (Y : SFLean.Full.Defs.Paths.Start N) :
    (∫ s, rotationPhase (projectedArea N n center s) (radiusTime N T n center s) ω
      ∂SFLean.Full.Slabs.rawSlab (SFLean.Full.Slabs.containerGas N unitLength a U center)
        (duration T) (Y,Y)) =
      containerPhaseKernel N U a T n center ω (packConfiguration Y) (packConfiguration Y) := by
  classical
  let f := fun s => rotationPhase (projectedArea N n center s) (radiusTime N T n center s) ω
  let K := fun σ : Equiv.Perm (Fin N) =>
    ((SFLean.Full.Defs.Paths.euclideanBridge N (duration T) Y (fun i => Y (σ i))).restrict
      (SFLean.Full.Defs.Paths.containerSurvives N unitLength a U)).map
        (fun x => ((⟨σ, σ.bijective⟩ : SFLean.Full.Defs.Paths.PermCode N), x))
  have hi : ∀ σ, Integrable f (K σ) := by
    intro σ
    apply (measurableEmbedding_prodMk_left
      (⟨σ, σ.bijective⟩ : SFLean.Full.Defs.Paths.PermCode N)).integrable_map_iff.mpr
    exact hkernel N hN U a T hopen hb ha hne n center hn ω
      (packConfiguration Y) (packConfiguration Y) σ
  change (∫ s, f s ∂(N.factorial : ℝ≥0∞)⁻¹ • Measure.sum K) = _
  rw [integral_smul_measure, Measure.sum_fintype, integral_finsetSum_measure
    (fun σ _ => hi σ)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul,
    containerPhaseKernel, Complex.ofReal_inv, Complex.ofReal_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  exact (measurableEmbedding_prodMk_left
    (⟨σ, σ.bijective⟩ : SFLean.Full.Defs.Paths.PermCode N)).integral_map _

theorem diagonal_slab_zero_outside (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (center : R3) (Y : SFLean.Full.Defs.Paths.Start N)
    (hY : Y ∉ SFLean.Full.Defs.Paths.containerAllowed N unitLength a U) :
    SFLean.Full.Slabs.rawSlab (SFLean.Full.Slabs.containerGas N unitLength a U center)
      (duration T) (Y,Y) = 0 := by
  have hz (σ : Equiv.Perm (Fin N)) :
      (SFLean.Full.Defs.Paths.euclideanBridge N (duration T) Y (fun i => Y (σ i))).restrict
        (SFLean.Full.Defs.Paths.containerSurvives N unitLength a U) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    apply measure_eq_zero_iff_ae_notMem.mpr
    have he := Measure.ae_smul_measure
      (SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint N (duration T) Y
        (fun i => Y (σ i))).2
      (SFLean.Full.Defs.Paths.endpointWeight N (duration T) Y (fun i => Y (σ i)))
    filter_upwards [he] with x hx
    intro hs
    exact hY (by simpa [hx.1] using hs SFLean.Full.Defs.Paths.zeroTime)
  simp [SFLean.Full.Slabs.rawSlab, SFLean.Full.Slabs.containerGas, hz]

theorem ContainerRotatingLoopDisintegrationStatementV2_holds :
    SFLean.Full.Operators.Fix.ContainerRotatingLoopDisintegrationStatementV2 := by
  intro hkernel hheat hmass hmoment N hN U a T hopen hb ha hne n center hn ω
  have hi := loop_phase_integrable hheat hmass hmoment N hN U a T hopen hb ha hne
    n center hn ω
  refine ⟨hi, ?_⟩
  let f := fun s => rotationPhase (projectedArea N n center s) (radiusTime N T n center s) ω
  let K := fun Y : SFLean.Full.Defs.Paths.Start N =>
    SFLean.Full.Slabs.rawSlab (SFLean.Full.Slabs.containerGas N unitLength a U center)
      (duration T) (Y,Y)
  have hK : Measurable K :=
    (SFLean.Full.W.SLW041.measurable_container_rawSlab N unitLength a U center hopen
      (duration T)).comp (measurable_id.prodMk measurable_id)
  have hloop : containerLoopLaw N U a T =
      ((SFLean.Full.Defs.Paths.configurationLebesgue N).restrict
        (SFLean.Full.Defs.Paths.containerAllowed N unitLength a U)).bind K :=
    SFLean.Full.W.SLW041.container_raw_loop N unitLength a U center hopen (duration T)
  have hiBind : Integrable f
      (((SFLean.Full.Defs.Paths.configurationLebesgue N).restrict
        (SFLean.Full.Defs.Paths.containerAllowed N unitLength a U)).bind K) := by
    rw [← hloop]
    exact hi
  calc
    (∫ X, containerPhaseKernel N U a T n center ω X X ∂ambientLaw N) =
        ∫ Y, containerPhaseKernel N U a T n center ω
          (packConfiguration Y) (packConfiguration Y)
          ∂SFLean.Full.Defs.Paths.configurationLebesgue N :=
      (configurationStart_preserving N).integral_comp
        (configurationEquiv N).measurableEmbedding
        (fun Y => containerPhaseKernel N U a T n center ω
          (packConfiguration Y) (packConfiguration Y))
    _ = ∫ Y, ∫ s, f s ∂K Y ∂SFLean.Full.Defs.Paths.configurationLebesgue N := by
      apply integral_congr_ae
      exact ae_of_all _ fun Y =>
        (diagonal_slab_integral hkernel N hN U a T hopen hb ha hne n center hn ω Y).symm
    _ = ∫ Y in SFLean.Full.Defs.Paths.containerAllowed N unitLength a U,
        ∫ s, f s ∂K Y ∂SFLean.Full.Defs.Paths.configurationLebesgue N := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro Y hY
      change (∫ s, f s ∂SFLean.Full.Slabs.rawSlab
        (SFLean.Full.Slabs.containerGas N unitLength a U center) (duration T) (Y,Y)) = 0
      rw [diagonal_slab_zero_outside N U a T center Y hY, integral_zero_measure]
    _ = ∫ s, f s ∂containerLoopLaw N U a T := by
      rw [hloop]
      exact (integral_bind_eq _ hK hiBind).symm

end SFLean.Full.W.FOX014
