module

public import SFLean.W.THW002.LocalRellich
public import SFLean.W.THW003.Identification
public import SFLean.W.THW009.ContainerRestriction
public import SFLean.W.THW019.CompactEmbedding
public import SFLean.W.THW020.Representation

@[expose] public section

namespace SFLean.Full.W.THX004

theorem compactEmbedding : SFLean.Full.Thermal.Energy.CompactEmbeddingStatement :=
  SFLean.Full.W.THW019.compactEmbedding_from_analytic_leaves
    SFLean.Full.W.THW002.LocalRellichStatement_holds
    SFLean.Full.W.THW009.ContainerRestrictionStatement_holds
    SFLean.Full.W.THW003.TorusJetIdentificationStatement_holds

theorem ResolventRepresentationStatement_holds :
    SFLean.Full.Thermal.Energy.ResolventRepresentationStatement :=
  SFLean.Full.W.THW020.resolventRepresentation_of_compactEmbedding compactEmbedding

end SFLean.Full.W.THX004
