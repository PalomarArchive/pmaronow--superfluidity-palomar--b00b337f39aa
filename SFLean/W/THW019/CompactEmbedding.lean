module

public import SFLean.W.THW019.CompactTransfer
public import SFLean.W.THW019.TorusCompact

@[expose] public section

namespace SFLean.Full.W.THW019

open SFLean.Full.Thermal.Energy

theorem compactEmbedding_from_analytic_leaves
    (hrellich : LocalRellichStatement) (hrestriction : ContainerRestrictionStatement)
    (hidentification : TorusJetIdentificationStatement) : CompactEmbeddingStatement := by
  intro g hg r j b
  cases g with
  | torus L => exact torus_compactEmbedding_of_identification hidentification L r j b
  | container U =>
    exact container_compactEmbedding_of_leaves hrellich hrestriction U hg.1.1 hg.1.2.1 r j b

end SFLean.Full.W.THW019
