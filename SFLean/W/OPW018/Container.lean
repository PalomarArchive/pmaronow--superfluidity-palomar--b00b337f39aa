module

public import SFLean.W.OPW018.BoundedAngular
public import SFLean.W.OPW018.SmoothAngular

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology
open SFLean.Full.Operators

namespace SFLean.Full.W.OPW018

theorem angular_symmetry : ContainerAngularSymmetryStatement := by
  intro N U a _ hbounded n center u v hu hv
  obtain ⟨C, hC, hb⟩ := angular_coefficient_bound (N := N) U a hbounded n center
  let B := boundedAngularPair (N := N) n center C hC
  have hc : Continuous (fun z : ContainerJet N × ContainerJet N => B z.1 z.2) :=
    boundedAngularPair_continuous n center C hC
  have he (x y : ContainerJet N) (hx : x ∈ containerFormDomain N U a) :
      B x y = angularPair n center x y := boundedAngularPair_eq n center C hC hb x y hx
  have hs : containerSmoothJets N U a ×ˢ containerSmoothJets N U a ⊆
      {z : ContainerJet N × ContainerJet N | B z.1 z.2 = star (B z.2 z.1)} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change B x y = star (B y x)
    rw [he x y (subset_closure hx), he y x (subset_closure hy)]
    exact angularPair_test_symmetry n center x y hx hy
  have hclosed : IsClosed
      {z : ContainerJet N × ContainerJet N | B z.1 z.2 = star (B z.2 z.1)} :=
    isClosed_eq hc (hc.comp continuous_swap).star
  have hmem : (v, u) ∈ closure (containerSmoothJets N U a ×ˢ containerSmoothJets N U a) := by
    rw [closure_prod_eq]
    exact ⟨hv, hu⟩
  have hh := closure_minimal hs hclosed hmem
  change B v u = star (B u v) at hh
  rwa [he v u hv, he u v hu] at hh

theorem ContainerRotatingPairStatement_holds :
    SFLean.Full.Operators.ContainerRotatingPairStatement :=
  rotatingPair_from_angular angular_integrable angular_symmetry

end SFLean.Full.W.OPW018
