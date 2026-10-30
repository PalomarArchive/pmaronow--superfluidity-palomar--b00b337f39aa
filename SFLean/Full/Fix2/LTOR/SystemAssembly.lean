module

public import SFLean.Full.Fix2.LTOR.SamplingNodes
public import SFLean.Full.Fix2.LTOR.Parameters
public import SFLean.Full.Fix2.LTOR.MassNodes
public import SFLean.Full.Fix2.LTOR.Events
public import SFLean.Full.Torus.SystemAssembly
public import SFLean.Full.Fix2.LTOR.Spatial
public import SFLean.Full.Fix2.LTOR.ScaledAssembly

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.Fix2.LTOR
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def H2AtV2 (p : SlabParams) (E : Exposed p) : Prop :=
  (∀ i ∈ rows p E, ∀ j ∈ slots p E,
    rowKernel p E i j univ ≤ ENNReal.ofReal (zplus p)) ∧
  (∀ i ∈ rows p E, ∀ k ∈ rows p E,
    anchor p E i = anchor p E k ∨ face p (anchor p E i) (anchor p E k) →
    ∀ j ∈ slots p E, ∀ l ∈ slots p E, accessibleV2 p E i j → accessibleV2 p E k l →
      ENNReal.ofReal (zminus p) ≤ rowKernel p E i l univ)

def SlabSystemStatementV2 : Prop :=
  ∀ c, PreparedV2 c → ∀ p, ScaledInput c p →
    (∀ E, attained p E → H1At p E ∧ H2AtV2 p E) ∧
    OneOpponentAt p c.Ct ∧ InsertionAt p c.Ct ∧ VulnerableAtV2 p c.H c.p1

theorem assemble_slab_system_v2 (ht : TableValidityStatement) (hr : NearbyRowsStatement)
    (hm : MassBoundsStatementV2) (hv : VulnerableTheoremStatementV2)
    (hparameters : VulnerableParameterBridgeStatementV2) : SlabSystemStatementV2 := by
  intro c hc p hp
  have htables := ht p hp.1
  have hi := hc.2.1.2.2 p hp.1 hp.2.1.1 hp.2.1.2.1
  have hparam := hparameters c hc p hp
  have hH : 0 < c.H := hc.1.1.1.2.2.1
  refine ⟨?_,hi.1,hi.2,hv p hp.1 c.H hH c.p1 hparam.2.2.2
    hparam.1 hparam.2.1 hparam.2.2.1 hp.2.2.2.2⟩
  intro E hE
  refine ⟨⟨?_,hr p hp.1 E (htables E hE).1⟩,hm p hp.1 E (htables E hE).1⟩
  intro i _ k _ hfar ω η hnear
  omega

end SFLean.Full.Fix2.LTOR
