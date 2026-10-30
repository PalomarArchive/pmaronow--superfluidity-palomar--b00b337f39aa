module

public import SFLean.Full.Contrib.CRM.Kernel
public import SFLean.W.F2SAN006.Kernels
public import SFLean.W.PATH005.Kernel

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.CRM05

open SFLean.Full.Contrib.CRM
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Energy

theorem measurable_toStart (j : ℕ) : Measurable (@SFLean.Full.Contrib.ARM.toStart j) := by
  apply Measurable.of_eval
  intro i
  exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply i)

/-- Killing only decreases the mass of the free Euclidean bridge. -/
theorem labelled_container_le_diagonal (U : Set R3) (r : ℝ) (j : ℕ) (u : ℝ)
    (X Y : Start j) :
    SFLean.Full.Thermal.Slab.labelledKernel (.container U) j r u X Y ≤
      endpointWeight j (SFLean.Full.Thermal.Slab.duration u) 0 0 := by
  exact PATH005.euclidean_bridge_le j (SFLean.Full.Thermal.Slab.duration u) X Y _

set_option backward.isDefEq.respectTransparency false in
theorem NativeKernelBoundsStatement_holds :
    SFLean.Full.Contrib.CRM.NativeKernelBoundsStatement := by
  intro U hU r j u _hr _hu
  let C := endpointWeight j (SFLean.Full.Thermal.Slab.duration u) 0 0
  have hC : C ≠ ⊤ := PATH005.endpoint_weight_ne_top j _ 0 0
  have hb (X Y : Config j) :
      SFLean.Full.Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r u
        (SFLean.Full.Contrib.ARM.toStart X) (SFLean.Full.Contrib.ARM.toStart Y) ≤ C :=
    labelled_container_le_diagonal _ r j u _ _
  refine ⟨fun X Y => ne_top_of_le_ne_top hC (hb X Y), ?_, C.toReal,
    ENNReal.toReal_nonneg, ?_⟩
  · change Measurable (fun p : Config j × Config j =>
      (SFLean.Full.Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r u
        (SFLean.Full.Contrib.ARM.toStart p.1)
        (SFLean.Full.Contrib.ARM.toStart p.2)).toReal)
    have hO : IsOpen (SFLean.Full.Thermal.Slab.physicalRegion
        (pathGeometry (.container U))) :=
      hU.1.1.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ))
    have hm := F2SAN006.measurable_labelledKernel
      (pathGeometry (.container U)) j r u hO
    have hp : Measurable (fun p : Config j × Config j =>
        (SFLean.Full.Contrib.ARM.toStart p.1, SFLean.Full.Contrib.ARM.toStart p.2)) :=
      ((measurable_toStart j).comp measurable_fst).prodMk
        ((measurable_toStart j).comp measurable_snd)
    exact (hm.comp hp).ennreal_toReal
  · intro X Y
    exact ENNReal.toReal_mono hC (hb X Y)

end SFLean.Full.W.CRM05
