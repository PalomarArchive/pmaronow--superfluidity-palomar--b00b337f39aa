module

public import SFLean.W.MGX078.Transport
public import SFLean.W.MGX078.ChartGeometry

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX078
open SFLean.Full.Defs SFLean.Full.Magnetic

def chartForward (hlaws : R02NamedLawsStatement) (p : Problem) (hp : Valid p) :
    Operators.ContainerL2 p.N →L[ℂ] Hilbert p :=
  maskedPullback hp.2.1.measurableSet (chartRepresentative_preserving hlaws p hp)

def chartBackward (hlaws : R02NamedLawsStatement) (p : Problem) (hp : Valid p) :
    Hilbert p →L[ℂ] Operators.ContainerL2 p.N :=
  maskedPullback (measurable_euclideanDomain p hp) (chartProject_preserving hlaws p hp)

theorem chartMaps (hlaws : R02NamedLawsStatement) (p : Problem) (hp : Valid p) :
    ChartMaps p (chartForward hlaws p hp) (chartBackward hlaws p hp) := by
  have hS := measurable_euclideanDomain p hp
  have hT := hp.2.1.measurableSet
  have ha := chartRepresentative_preserving hlaws p hp
  have hb := chartProject_preserving hlaws p hp
  have hbT : MapsTo (chartProject p.N p.M) (euclideanDomain p) p.domain :=
    fun _ hX => chartProject_mem p hX
  have haS : MapsTo (chartRepresentative p.N p.M) p.domain (euclideanDomain p) :=
    fun _ hX => chartRepresentative_mem p hp hX
  have hab : ∀ X ∈ euclideanDomain p,
      chartRepresentative p.N p.M (chartProject p.N p.M X) = X :=
    fun _ hX => chartRepresentative_project p.N p.M (euclideanDomain_subset_cube p hX)
  have hba : ∀ X ∈ p.domain,
      chartProject p.N p.M (chartRepresentative p.N p.M X) = X :=
    fun X _ => chartProject_representative p.N p.M X
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    exact ⟨maskedPullback_norm_eq hS hT ha hb hbT hab f hf,
      maskedPullback_inverse hS hT ha hb hbT hab f hf⟩
  · intro g hg
    exact ⟨maskedPullback_norm_eq hT hS hb ha haS hba g hg,
      maskedPullback_inverse hT hS hb ha haS hba g hg⟩
  · intro f
    filter_upwards [maskedPullback_coe hT ha f] with X hX hD
    exact hX.trans (indicator_of_mem hD _)
  · exact maskedPullback_supported hT ha
  · exact maskedPullback_supported hS hb

theorem R03ChartIsometryStatement_holds : SFLean.Full.Magnetic.R03ChartIsometryStatement := by
  intro _ hlaws p hp
  exact ⟨chartForward hlaws p hp, chartBackward hlaws p hp, chartMaps hlaws p hp⟩

end SFLean.Full.W.MGX078
