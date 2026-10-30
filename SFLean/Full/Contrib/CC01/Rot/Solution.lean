module

public import SFLean.Full.Contrib.CC01.Rot.Physical
public import SFLean.Full.Contrib.CC01.Rot.PotentialAtZero
public import SFLean.Full.Contrib.CC01.Rot.GaussianLimit

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

/-- The physical trace adapter, with no trace identification premise. -/
theorem rotating_trace_from_interfaces (h9 : N9SemigroupStatement)
    (h11 : N11ContinuityStatement) (hgauss : N12GaussianTaylorStatement)
    (hweak : SymmetricWeakEigenStatement) : Fix2.OP.ContainerRotatingDiagonalTraceStatementV2 := by
  intro _ _ N hN U a T hU hb ha hne n center hn ω
  have hi := FOX012.containerPhaseKernel_diagonal_integrable N U a T hU hb n center hn ω
  refine ⟨hi, ?_⟩
  let g := physicalGas N U a T
  have hg : ValidGas g := physicalGas_valid N hN U a T hU hb ha hne
  have hp := physical_trace (eigenAction_of_weak hweak) (magneticFK_of_leaves h9 h11 hgauss)
    g hg center (ω • n)
  have hpartition : rotatingPartition g center (ω • n) =
      Operators.containerPartition N U a T n center ω := by
    unfold rotatingPartition gasDomain Operators.containerPartition
    rw [MGX031.rotatingVectorEnergy_smul, physical_container]
    rfl
  rw [hpartition] at hp
  refine hp.trans ?_
  have hstart (X : Paths.Start N) : Fix2.OP.configurationStart (startAmbient X) = X := by
    ext i c
    rfl
  have hkernel (X : Paths.Start N) :
      containerSymKernel g center (ω • n) true (beta g) X X =
        Fix2.OP.containerPhaseKernel N U a T n center ω (startAmbient X) (startAmbient X) := by
    exact (congrArg₂ (containerSymKernel g center (ω • n) true (beta g))
      (hstart X) (hstart X)).symm.trans
        (kernel_dictionary N U a T hU n center ω (startAmbient X) (startAmbient X))
  have hi' : IntegrableOn (fun X => Fix2.OP.containerPhaseKernel N U a T n center ω X X)
      (Operators.containerAllowed N (container g) a) (Operators.ambientLaw N) := hi.integrableOn
  calc
    _ = ∫ X in Paths.containerAllowed N Fix2.OP.unitLength a U,
        Fix2.OP.containerPhaseKernel N U a T n center ω (startAmbient X) (startAmbient X)
          ∂Paths.configurationLebesgue N := integral_congr_ae (ae_of_all _ hkernel)
    _ = ∫ X in Operators.containerAllowed N (container g) a,
        Fix2.OP.containerPhaseKernel N U a T n center ω X X ∂Operators.ambientLaw N :=
      F2MAG003.startAmbient_setIntegral g _ hi'
    _ = _ := by
      rw [physical_container]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun X hout =>
        FOX012.containerPhaseKernel_eq_zero N U a T n center ω X X hout

/-- The final diagnostic has exactly two mathematical leaves. -/
theorem rotating_trace_of_leaves (hlimit : GaussianTaylorLimitStatement)
    (hweak : SymmetricWeakEigenStatement) : Fix2.OP.ContainerRotatingDiagonalTraceStatementV2 :=
  rotating_trace_from_interfaces composition (continuity_of_gaussian (gaussian_of_limit hlimit))
    (gaussian_of_limit hlimit) hweak

end SFLean.Full.Contrib.CC01.Rot
