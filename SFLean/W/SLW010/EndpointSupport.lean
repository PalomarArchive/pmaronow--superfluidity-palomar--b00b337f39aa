module

public import SFLean.W.SLW010.BridgeFacts
public import SFLean.W.SLW010.EndpointGeneric
public import SFLean.W.PATH013.Domains

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW010
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] euclideanBridge torusBridge

theorem EndpointSupportStatement_holds : SFLean.Full.Slabs.EndpointSupportStatement := by
  constructor
  · intro N L a _ β δ _
    have : Fact (0 < L.val) := ⟨L.property⟩
    apply endpoint_support (torusGas N L a) β δ
    · intro s Y Z
      change ∀ᵐ x ∂torusBridge N L s (representative N L Y) (representative N L Z),
        x zeroTime = Y ∧ x oneTime = Z
      simpa only [SFLean.Full.W.PATH024.project_representative] using
        torus_endpoints N L s (representative N L Y) (representative N L Z)
    · intro s
      exact measurable_rawSlab _ s
        (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 N L a).2.measurableSet
        (measurable_physical_bridge_torus N L a s)
    · intro s
      apply rawSlab_uniform_bound
      obtain ⟨C, hC, hb⟩ := torus_uniform_bound N L s
      exact ⟨C, hC, fun Y Z => hb (representative N L Y) (representative N L Z)⟩
  · intro N L a Ω x₀ hs β δ _
    apply endpoint_support (containerGas N L a Ω x₀) β δ
    · exact euclidean_endpoints N
    · intro s
      exact measurable_rawSlab _ s
        (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hs.2.2.1).2.measurableSet
        (SFLean.Full.W.PATH024.measurable_euclideanBridge N s)
    · intro s
      exact rawSlab_uniform_bound _ s (euclidean_uniform_bound N s)

end SFLean.Full.W.SLW010
