module

public import SFLean.W.MGX045.Representation
public import SFLean.W.MGX045.Density

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.MGX045

open SFLean.Full.Magnetic

theorem resolvent_from_components
    (hgraph : R09LinearGraphStatement) (hint : N14IntegrabilityStatement)
    (hsesqui : N14SesquilinearStatement) (hcoerc : N14CoercivityStatement)
    (hbuild : N14ResolventBuildStatement) : N14ResolventStatement :=
  selectedResolvent
    (hbuild (N14RepresentationStatement_holds hgraph hint hsesqui hcoerc)
      hint hsesqui hcoerc)

theorem resolventIdentity_from_components
    (hgraph : R09LinearGraphStatement) (hint : N14IntegrabilityStatement)
    (hsesqui : N14SesquilinearStatement) (hcoerc : N14CoercivityStatement)
    (hbuild : N14ResolventBuildStatement) (hlift : N13GraphStatement)
    (hpair : N14TestPairingStatement) (hlaplace : N15LaplaceTestEquationStatement)
    (hgen : N12GeneratorStatement) (hsem : ∀ p, Valid p → SemigroupPackage p) :
    N15ResolventIdentityStatement :=
  identifyResolvent (N14RepresentationStatement_holds hgraph hint hsesqui hcoerc)
    (resolvent_from_components hgraph hint hsesqui hcoerc hbuild)
    (N15TestDensityStatement_holds hlift hint hcoerc hpair hlaplace hgen hsem)

end SFLean.Full.W.MGX045
