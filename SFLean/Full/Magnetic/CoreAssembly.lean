module

public import SFLean.Full.Magnetic.ResolventAssembly
public import SFLean.Full.Magnetic.GraphAssembly
public import SFLean.Full.Magnetic.PotentialNodes

@[expose] public section

/-! The complete route (a-prime) is assembled from its explicitly named leaves. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic

theorem assemble_core
    (h1 : N1BorelStatement) (halg : N1AlgebraStatement) (h2 : N2WienerStatement)
    (h3 : N3ConvergenceStatement) (h4 : N4FreeAdditivityStatement)
    (hrev : N5ReversalStatement) (h7 : N7FreeMomentStatement) (horth : N7EndpointOrthogonalityStatement)
    (hcell : R01CellStatement) (hlaw : R02NamedLawsStatement) (hchart : R03ChartIsometryStatement)
    (htestchart : R04TestTransportStatement) (hclosure : R04ClosureTransportStatement)
    (hbuffer : R06BufferedGeometryStatement) (hlocal : R07ClosedSupportStatement)
    (hlinear : R09LinearGraphStatement) (hmarg : N8EndpointMarginalsStatement)
    (hmult : N8MultiplierStatement) (hbounded : N8BoundedPairingStatement)
    (hsupp : N8SupportStatement) (h9 : N9SemigroupStatement) (h10 : N10SelfAdjointStatement)
    (h11 : N11ContinuityStatement) (hexit : N12ExitTailStatement) (hrem : N12PhaseRemainderStatement)
    (hgauss : N12GaussianTaylorStatement) (hremove : N12KillRemovalStatement)
    (hreflection : N13PhaseReflectionStatement) (hdefect : N13LaplaceDefectStatement)
    (hheat : N13UniformHeatBoundStatement) (hlift : N13FreeGraphLiftStatement)
    (hbsupport : N13BufferedSupportStatement) (hblimit : N13BufferedLimitStatement)
    (hweakclosed : N13WeakClosedGraphStatement) (hint : N14IntegrabilityStatement)
    (hsesqui : N14SesquilinearStatement) (hcoerc : N14CoercivityStatement)
    (hriesz : N14RepresentationStatement) (hbuild : N14ResolventBuildStatement)
    (hpair : N14TestPairingStatement) (hlaplace : N15LaplaceTestEquationStatement)
    (hdensity : N15TestDensityStatement) (happrox : N15PotentialApproximationStatement)
    (hocc : N15OccupationConvergenceStatement) (hpathlimit : N15TransitionLimitStatement)
    (hformlimit : N15FormResolventLimitStatement) (hcfc : N15FunctionalCalculusLimitStatement) :
    CorePackageStatement := by
  have h8 := selectedTransition (hbounded hmarg hmult h2 h1 hcell)
  have hsem := assemble_semigroup h8 h4 hrev h7 h9 h10 h11
  have hgen := assemble_generator halg h3 h7 horth h8 hexit hrem hgauss hremove
  have hgraph := assemble_graph hheat hreflection hdefect hlift hbsupport hblimit hweakclosed
    h7 h8 hsupp hsem hbuffer hlocal hlinear
  have hsolve := hriesz hlinear hint hsesqui hcoerc
  have hres := selectedResolvent (hbuild hsolve hint hsesqui hcoerc)
  have hweak := hdensity hgraph hint hcoerc hpair hlaplace hgen hsem
  have hid := identifyResolvent hsolve hres hweak
  have hregular := assemble_regularFK hsem hres hid
  have hfk := assemble_boundedFK hregular happrox h8 hocc hpathlimit hres hint hcoerc hformlimit hcfc
  exact ⟨assemble_R0 hcell hlaw hchart htestchart hclosure,
    assemble_G1a h8 hsem, assemble_G1b hres hgen hgraph hregular, hfk⟩

end SFLean.Full.Magnetic
