module

public import SFLean.W.CMM06.ContainerChart
public import SFLean.W.CC01.CDT.KernelLaws

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.CMM06.Container
open SFLean.Full.Contrib.CMM
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.W.F2OP008 (assembleConfiguration)

theorem symmetric_project (N : ℕ) (U : Set R3) (r t : ℝ) (X Y : Start N) :
    symmetricKernel (.container U) N r t X Y =
      SFLean.Full.Fix2.OP.containerKernelMass N U r (duration t)
        (assembleConfiguration X) (assembleConfiguration Y) := by
  simp only [SFLean.Full.Fix2.OP.containerKernelMass, symmetricKernel,
    labelledKernel, freeBridge, F2SAN006.survival_container,
    F2OP008.configurationStart_assemble]
  rfl

def originalKernel (a : Application) (U : Set R3) (t : ℝ) (X Y : Start a.q.N) : ℝ :=
  (symmetricKernel (.container U) a.q.N (radius (containerJob a U).q) t X Y).toReal

theorem originalKernel_project (a : Application) (U : Set R3) (t : ℝ) (ht : 0 < t)
    (X Y : Start a.q.N) :
    (originalKernel a U t X Y : ℂ) =
      SFLean.Full.Fix2.OP.containerKernel a.q.N U (radius (containerJob a U).q) t
        (assembleConfiguration X) (assembleConfiguration Y) := by
  unfold originalKernel
  rw [symmetric_project]
  have hd : duration t = ⟨t, ht⟩ := by
    apply Subtype.ext
    simp [duration, ht]
  rw [hd]
  simp only [SFLean.Full.Fix2.OP.containerKernel, dif_pos ht]

theorem application_allowed_nonempty (a : Application) (U : Set R3)
    (ha : (containerJob a U).Valid) :
    (SFLean.Full.Operators.containerAllowed a.q.N U
      (radius (containerJob a U).q)).Nonempty := by
  by_contra hn
  have hz (X : Start a.q.N) :
      symmetricKernel (.container U) a.q.N (radius (containerJob a U).q)
        (beta (containerJob a U).q) X X = 0 := by
    rw [symmetric_project]
    exact CC01.CDT.mass_zero_left _ _ _ _ _ _ (fun h => hn ⟨_, h⟩)
  have hp := ha.2.2.2.2.2.2.2.2.1
  change 0 < ∫⁻ X, symmetricKernel (.container U) a.q.N
    (radius (containerJob a U).q) (beta (containerJob a U).q) X X
    ∂configurationLebesgue a.q.N at hp
  simp only [hz, lintegral_zero] at hp
  exact lt_irrefl _ hp

end SFLean.Full.W.CMM06.Container
