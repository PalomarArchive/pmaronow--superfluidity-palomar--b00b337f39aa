module

public import SFLean.Full.Contrib.CC01.Rot.Trace
public import SFLean.Full.Contrib.CC01.Rot.EigenAction
public import SFLean.W.F2MAG001.Tests
public import SFLean.W.F2MAG002.Kernel
public import SFLean.W.F2MAG003.Pair
public import SFLean.W.MGX025.Integrability
public import SFLean.W.MGX026.Completion
public import SFLean.W.MGX027.ScalarPartition
public import SFLean.W.MGX031.Angular
public import SFLean.W.FOX012.DiagonalIntegrability
public import SFLean.Full.Fix2.OP.PhaseSplits

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

theorem physical_trace (hact : N19BoseEigenActionStatement) (hfk : MagneticFKStatement)
    (g : Gas) (hg : ValidGas g) (center field : R3) :
    ((rotatingPartition g center field).toReal : ℂ) = containerDiagonal g center field true := by
  obtain ⟨M, offset, b, R, hp, he, hpi, hne⟩ :=
    F2MAG003.N19EmbeddingStatementV2_holds g hg center field true
  let p := embeddedProblem g M offset center field true b R
  obtain ⟨hi, htrace⟩ := cell_trace hact hfk p hp hne hpi (beta g)
  have hlevel := Fix2.MAG.containerMinmaxV2 F2MAG001.N19ContainerTestsStatementV2_holds
    Fix2.MAG.containerClosureV2 F2MAG003.N19ContainerPairStatementV2_holds cell laws chart
    MGX025.N20AngularIntegrabilityStatement_holds MGX026.N20CompletionStatement_holds
    g hg M offset center field true b R hp he
  change symHeatSum p (beta g).val = rotatingPartition g center field at hlevel
  obtain ⟨_, htransport⟩ := Fix2.MAG.containerDiagonalV2
    F2MAG002.N19ContainerKernelStatementV2_holds Fix2.MAG.containerNamedLawsV2
    cell laws killing algebra bridgeAdd g hg M offset center field true b R hp he hi
  rw [← hlevel]
  exact htrace.trans htransport

def physicalGas (N : ℕ) (U : Set R3) (a : ℝ) (T : Operators.Temperature) : Gas :=
  ⟨N, Fix2.OP.unitLength, a, U, T⟩

theorem physicalGas_valid (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (T : Operators.Temperature) (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (Operators.containerAllowed N U a).Nonempty) : ValidGas (physicalGas N U a T) := by
  have hUneq : U.Nonempty := by
    obtain ⟨X, hX⟩ := hne
    exact ⟨Operators.position X ⟨0, hN⟩, (hX.1 ⟨0, hN⟩)⟩
  refine ⟨hN, ha, hU, hb, hUneq, ?_⟩
  obtain ⟨X, hX⟩ := hne
  exact ⟨Fix2.OP.configurationStart X, (FOX012.configurationStart_mem_iff N U a X).mpr hX⟩

theorem physical_container (N : ℕ) (U : Set R3) (a : ℝ) (T : Operators.Temperature) :
    container (physicalGas N U a T) = U := by
  ext x
  simp [container, physicalGas, Operators.dilate, Fix2.OP.unitLength]

theorem timeLaw_eq : Magnetic.timeLaw = Fix2.OP.timeLaw := by
  unfold Magnetic.timeLaw Fix2.OP.timeLaw
  congr 1
  funext t
  apply Subtype.ext
  dsimp [Magnetic.clampTime, Fix2.OP.clampTime]
  rcases le_total t 0 with ht | ht
  · simp [max_eq_left ht, min_eq_right (ht.trans zero_le_one)]
  · rcases le_total t 1 with ht1 | ht1
    · simp [max_eq_right ht, min_eq_right ht1]
    · simp [max_eq_right ht, min_eq_left ht1]

theorem centrifugal_scalar (N : ℕ) (center n : R3) (ω : ℝ) (X : Paths.Start N) :
    centrifugalPotential center (ω • n) (startAmbient X) =
      -(ω ^ 2 / 4) * ∑ i : Fin N, ‖Paths.cross3 n (X i - center)‖ ^ 2 := by
  have hc (y : R3) : Paths.cross3 (ω • n) y = ω • Paths.cross3 n y := by
    ext c
    fin_cases c <;> simp [Paths.cross3, crossProduct, PiLp.smul_apply] <;> ring
  simp only [centrifugalPotential, hc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum]
  change -(1 / 4 : ℝ) * (ω ^ 2 * ∑ i : Fin N, ‖Paths.cross3 n (X i - center)‖ ^ 2) = _
  ring

/-- The two fixed phase conventions agree before taking any trace. -/
theorem kernel_dictionary (N : ℕ) (U : Set R3) (a : ℝ) (T : Operators.Temperature)
    (hU : IsOpen U) (n center : R3) (ω : ℝ) (X Y : Operators.Ambient N) :
    containerSymKernel (physicalGas N U a T) center (ω • n) true (beta (physicalGas N U a T))
      (Fix2.OP.configurationStart X) (Fix2.OP.configurationStart Y) =
        Fix2.OP.containerPhaseKernel N U a T n center ω X Y := by
  have hS := (PATH013.DomainMeasurableStatement_holds.2 N Fix2.OP.unitLength a U hU).2.measurableSet
  have hpot (x : Paths.ContainerPath N) :
      (∫ s, centrifugalPotential center (ω • n) (startAmbient (x s)) ∂Magnetic.timeLaw) =
        -(ω ^ 2 / 4) * ∫ s, ∑ i : Fin N, ‖Operators.cross3 n (x s i - center)‖ ^ 2
          ∂Fix2.OP.timeLaw := by
    simp_rw [centrifugal_scalar, timeLaw_eq]
    rw [integral_const_mul]
    rfl
  dsimp only [containerSymKernel, physicalGas]
  unfold Fix2.OP.containerPhaseKernel
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [containerKernel]
  dsimp only
  rw [integral_indicator hS]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [Fix2.OP.containerPhaseIntegrand, Operators.rotationPhase,
      Fix2.OP.projectedArea, Paths.directionalArea, euclideanArea, Paths.area,
      inner_smul_left, Real.ringHom_apply, hpot,
      Fix2.OP.radiusTime, Fix2.OP.radiusIntegrand, physicalGas, beta]
    congr 1
    simp only [ite_true]
    rw [hpot x]
    simp only [Operators.cross3, Paths.cross3]
    push_cast
    ring

end SFLean.Full.Contrib.CC01.Rot
