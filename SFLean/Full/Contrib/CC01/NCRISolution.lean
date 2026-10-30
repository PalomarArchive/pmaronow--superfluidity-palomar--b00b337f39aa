module

public import SFLean.Full.Contrib.CC01.Model.Route.CloseSelected
public import SFLean.Full.Contrib.CC01.Model.Move.RefreshBorel
public import SFLean.Full.Contrib.CC01.Model.Move.Solution
public import SFLean.Full.Contrib.CC01.Model.Row.JointSolution
public import SFLean.W.CC01.Rot.EndpointFinish
public import SFLean.Full.Contrib.CC01.NCRIClose.CloseFK

@[expose] public section

/-! Conditional NCRI assembly (Theorem 1.2 with container Remark 1.7) from the container
thermal supply and the fixed spectral heat-kernel identity. The unconditional release
derives these inputs.

**S01 (container Feynman–Kac).** `SFLean.Full.Fix2.OP.ContainerHeatKernelStatementV2`: the fixed killed
Bose Euclidean container kernel represents the actual spectral heat operator of the Dirichlet (H¹₀) form
on the hard-core configuration domain of an arbitrary bounded open container, with absolute
integrability. Literature: K. Broderix, D. Hundertmark, H. Leschke, *Continuity properties of
Schrödinger semigroups with magnetic fields*, Rev. Math. Phys. 12 (2000) 181–225, Prop. 2.9 and
Thms. 3.1/6.1 (zero field, zero potential; the source's kinetic ½(−i∇)² corresponds to time 2t).
The unconditional container identity is proved in `SFLean/W/RELNC/S01.lean`.

The statement types are the definition-only companions in `SFLean/Full/Challenge/V2/NCRIDefinitions.lean`. -/
namespace SFLean.Full.Contrib.CC01.NCRISolution
open SFLean.Full.Contrib.CC01.Model

/-- Conditional NCRI target from the fixed spectral heat-kernel identity. -/
def NCRIChallengeGivenS01Statement : Prop :=
  SFLean.Full.Fix2.OP.ContainerHeatKernelStatementV2 →
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement

theorem theorem_1_2_of_S01 : NCRIChallengeGivenS01Statement := by
  intro hKernel
  have hMove := Move.move_projection_of_refresh_measurable Route.route_coding Move.refresh_measurable
  have hSupport := Move.move_support_of_physical_support Move.refresh_measurable Move.physical_support
  have hRouteArea := Move.route_area_of_refresh_measurable Move.refresh_measurable
  have hArea := Route.area_family_selected hMove hSupport hRouteArea Row.row_bounds
  have hFK := SFLean.Full.W.CC01.CDT.heatKernel_iff_eigenfunctions.1 hKernel
  have hDiagonal := SFLean.Full.W.CC01.CDT.diagonalTrace_of_eigenfunctions hFK
  have hRotation := SFLean.Full.W.CC01.ContainerRotatingDiagonalTraceStatementV2_holds
  exact SFLean.Full.Contrib.CC01.NCRI.ncri_challenge_of_area hArea
    SFLean.Full.W.LNX055.NormalizerStatement_holds SFLean.Full.W.LNX003.ContainerAreaL2Statement_holds
    SFLean.Full.W.LNX056.RadiusStatement_holds
    (SFLean.Full.Contrib.CC01.NCRI.physical_classical_inertia hDiagonal)
    (SFLean.Full.Contrib.CC01.NCRI.rotating_regularity hKernel hDiagonal hRotation)
    SFLean.Full.W.LNX004.CovarianceRayleighStatement_holds
    (SFLean.Full.W.CC01.ScalarResponseFromTraceStatement_holds hKernel hDiagonal hRotation)

/-- Equivalent entry point from the narrower energy-domain form of the same foundation (which implies
S01 by `SFLean.Full.W.CC01.CFK.containerHeatKernel_of_killedEnergyDomain`). -/
theorem theorem_1_2_of_energy_domain
    (hEnergy : SFLean.Full.Contrib.CC01.CFK.ContainerKilledEnergyDomainStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  SFLean.Full.Contrib.CC01.NCRIClose.ncri_challenge_of_energy_domain hEnergy

end SFLean.Full.Contrib.CC01.NCRISolution
