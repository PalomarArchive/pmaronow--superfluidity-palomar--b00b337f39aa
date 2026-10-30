module

public import SFLean.W.CMM06.ContainerDictionary
public import SFLean.W.CMM06.Kernel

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
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.W.F2OP008 (assembleConfiguration)

theorem originalLaw_finite (a : Application) (U : Set R3)
    (ha : (containerJob a U).Valid) : IsFiniteMeasure (containerJob a U).law := by
  refine ⟨?_⟩
  change (configurationLebesgue a.q.N).restrict
    (allowed (.container U) a.q.N (radius (containerJob a U).q)) univ < ⊤
  rw [Measure.restrict_apply_univ, F2SAN006.allowed_container]
  change configurationLebesgue a.q.N
    (containerAllowed a.q.N SFLean.Full.Fix2.OP.unitLength (radius (containerJob a U).q) U) < ⊤
  rw [← F2OP008.containerAllowed_measure_eq _ _ _ ha.2.1.1.1]
  exact F2OP008.containerAllowed_measure_lt_top _ _ _ ha.2.1.1.2.1

theorem originalKernel_measurable (a : Application) (U : Set R3)
    (ha : (containerJob a U).Valid) (t : ℝ) :
    Measurable (fun z : Start a.q.N × Start a.q.N =>
      (originalKernel a U t z.1 z.2 : ℂ)) :=
  Complex.measurable_ofReal.comp
    (F2SAN006.measurable_symmetricKernel (.container U) a.q.N
      (radius (containerJob a U).q) t ha.2.1.1.1).ennreal_toReal

theorem originalKernel_bounded (a : Application) (U : Set R3)
    (t : ℝ) (ht : 0 < t) :
    ∀ z : Start a.q.N × Start a.q.N,
      ‖(originalKernel a U t z.1 z.2 : ℂ)‖ ≤ (endpointWeight a.q.N ⟨t, ht⟩ 0 0).toReal := by
  intro z
  rw [originalKernel_project a U t ht]
  exact F2OP008.norm_containerKernel_le _ _ _ _ ht _ _

theorem originalKernel_symmetric (a : Application) (U : Set R3)
    (ha : (containerJob a U).Valid) (t : ℝ) (X Y : Start a.q.N) :
    originalKernel a U t X Y = originalKernel a U t Y X := by
  unfold originalKernel
  rw [F2SAN006.symmetric_symmetry (.container U) _ _ _ ha.2.1.1.1]

theorem originalKernel_permute_left (a : Application) (U : Set R3)
    (ha : (containerJob a U).Valid) (t : ℝ) (ht : 0 < t)
    (π : Equiv.Perm (Fin a.q.N)) (X Y : Start a.q.N) :
    originalKernel a U t (fun i => X (π i)) Y = originalKernel a U t X Y := by
  apply Complex.ofReal_injective
  rw [originalKernel_project a U t ht, originalKernel_project a U t ht]
  exact CC01.CDT.kernel_permute_left a.q.N U (radius (containerJob a U).q)
    ha.2.1.1.1 t π (assembleConfiguration X) (assembleConfiguration Y)

theorem kernelAction_mem (a : Application) (U : Set R3)
    (ha : (containerJob a U).Valid) (t : ℝ) (ht : 0 < t) :
    letI := originalLaw_finite a U ha
    ∀ f : OriginalLabelled (containerJob a U).geometry,
      kernelAction (containerJob a U).law (originalKernel a U t)
        (originalKernel_measurable a U ha t)
        (endpointWeight a.q.N ⟨t, ht⟩ 0 0).toReal
        (originalKernel_bounded a U t ht) f ∈
          SFLean.Full.Contrib.AMM.originalSymmetric (containerJob a U) := by
  letI := originalLaw_finite a U ha
  intro f
  apply (original_mem_iff (containerJob a U) ha _).mpr
  intro π
  have hp := SDX004.originalRestricted_preserving (containerJob a U).geometry
    (AMM17.geometry_colorBounds _ ha) (AMM17.geometry_permutationInvariant _) π
  have hc := kernelAction_coe (containerJob a U).law (originalKernel a U t)
    (originalKernel_measurable a U ha t) _ (originalKernel_bounded a U t ht) f
  filter_upwards [hc, hp.quasiMeasurePreserving.ae hc] with X hX hπ
  exact hπ.trans ((integral_congr_ae (Filter.Eventually.of_forall fun Y =>
    congrArg (fun z : ℝ => (z : ℂ) * f Y)
      (originalKernel_permute_left a U ha t ht π X Y))).trans hX.symm)

end SFLean.Full.W.CMM06.Container
