module

public import SFLean.W.THW019.CompactEmbedding
public import SFLean.W.THW002.LocalRellich
public import SFLean.W.THW009.ContainerRestriction
public import SFLean.W.THW003.Identification

@[expose] public section

namespace SFLean.Full.W.THX003

theorem CompactEmbeddingStatement_holds :
    SFLean.Full.Thermal.Energy.CompactEmbeddingStatement :=
  SFLean.Full.W.THW019.compactEmbedding_from_analytic_leaves
    SFLean.Full.W.THW002.LocalRellichStatement_holds
    SFLean.Full.W.THW009.ContainerRestrictionStatement_holds
    SFLean.Full.W.THW003.TorusJetIdentificationStatement_holds

end SFLean.Full.W.THX003
