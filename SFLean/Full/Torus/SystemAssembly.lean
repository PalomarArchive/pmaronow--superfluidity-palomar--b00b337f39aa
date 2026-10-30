module

public import SFLean.Full.Torus.ScaledAssembly

@[expose] public section

/-! Corollary 9.12 in concrete torus coordinates; exact thresholds and unconditional laws. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

def H1At (p : SlabParams) (E : Exposed p) : Prop :=
  (∀ i ∈ rows p E, ∀ k ∈ rows p E,
    123 < cellDist p (anchor p E i) (anchor p E k) → ∀ ω η, pass p E i k ω η) ∧
  (∀ i ∈ rows p E,
    ((rows p E).filter (fun k => cellDist p (anchor p E i) (anchor p E k) ≤ 123)).card ≤
      247^3*p.m*p.M)
def H2At (p : SlabParams) (E : Exposed p) : Prop :=
  (∀ i ∈ rows p E, ∀ j ∈ slots p E,
    rowKernel p E i j univ ≤ ENNReal.ofReal (zplus p)) ∧
  (∀ i ∈ rows p E, ∀ k ∈ rows p E,
    anchor p E i = anchor p E k ∨ face p (anchor p E i) (anchor p E k) →
    ∀ j ∈ slots p E, ∀ l ∈ slots p E, accessible p E i j → accessible p E k l →
      ENNReal.ofReal (zminus p) ≤ rowKernel p E i l univ)
def SlabSystemStatement : Prop :=
  ∀ c, Prepared c → ∀ p, ScaledInput c p →
    (∀ E, attained p E → H1At p E ∧ H2At p E) ∧
    OneOpponentAt p c.Ct ∧ InsertionAt p c.Ct ∧ VulnerableAt p c.H c.p1

theorem assemble_slab_system (ht : TableValidityStatement) (hr : NearbyRowsStatement)
    (hm : MassBoundsStatement) (hv : VulnerableTheoremStatement)
    (hparameters : VulnerableParameterBridgeStatement) : SlabSystemStatement := by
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

theorem certificate_monotonicity : CertificateMonotonicityStatement := by
  intro p hD H H' hHH v s hs
  rcases hs with ⟨h1,h2,h3,h4,h5,h6⟩
  exact ⟨h1,h2,h3,h4.trans (mul_le_mul_of_nonneg_right hHH hD.le),h5,h6⟩

end SFLean.Full.Torus
