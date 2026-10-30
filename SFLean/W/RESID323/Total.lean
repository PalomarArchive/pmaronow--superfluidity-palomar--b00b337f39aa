module

public import SFLean.W.RESID323.Support
public import SFLean.W.RESID14.Encoding
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID323
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID219
open SFLean.Full.Contrib.RESID323

theorem productScalar_separates (U : Set Point) (hU : geometryValid (.container U))
    (e : ℕ → Scalar (.container U) 1)
    (hc : closure (Submodule.span ℂ (range e) : Set (Scalar (.container U) 1)) =
      scalarCarrier (.container U) (-1) 1 true)
    (n : ℕ) (f : Scalar (.container U) (n + 1))
    (hf : ∀ᵐ X ∂configLaw (.container U) (n + 1),
      X ∉ allowed (.container U) (-1) (n + 1) univ → f X = 0)
    (ho : ∀ m, inner ℂ (productScalar e n m) f = 0) : f = 0 := by
  have hbase (f : Scalar (.container U) 1)
      (hf : ∀ᵐ X ∂configLaw (.container U) 1,
        X ∉ allowed (.container U) (-1) 1 univ → f X = 0)
      (ho : ∀ k, inner ℂ (e k) f = 0) : f = 0 := by
    apply closedSpan_separates e f ?_ ho
    rw [hc, ← oneParticle_carrier_eq]
    exact THW018.container_labelled_density U hU (-1) 1 hf
  induction n with
  | zero => exact hbase f hf (fun k => ho (fun _ => k))
  | succ n ih =>
    let := THW079.configLaw_sigmaFinite (.container U) (n + 1)
    let := THW079.configLaw_sigmaFinite (.container U) 1
    let : MeasureTheory.IsSeparable (configLaw (.container U) (n + 1)) := inferInstance
    let T := RESID14.pullbackEquiv (THW079.splitConfig (n + 1) 1)
      (THW079.splitConfig_preserving (.container U) (n + 1) 1)
    let F := T.symm f
    have hTF : T F = f := T.apply_symm_apply f
    have hcoe := Lp.coeFn_compMeasurePreserving F
      (THW079.splitConfig_preserving (.container U) (n + 1) 1)
    change T F =ᵐ[configLaw (.container U) (n + 1 + 1)]
      (fun X => F (THW079.splitConfig (n + 1) 1 X)) at hcoe
    rw [hTF] at hcoe
    have hpush := (THW079.splitConfig_preserving (.container U) (n + 1) 1).symm
      (THW079.splitConfig (n + 1) 1)
    have hsupport : ∀ᵐ Z ∂(configLaw (.container U) (n + 1)).prod
        (configLaw (.container U) 1),
        Z ∉ allowed (.container U) (-1) (n + 1) univ ×ˢ
          allowed (.container U) (-1) 1 univ → F Z = 0 := by
      filter_upwards [hpush.quasiMeasurePreserving.ae hf,
        hpush.quasiMeasurePreserving.ae hcoe] with Z hZ hcZ
      intro hnot
      have hn : (THW079.splitConfig (n + 1) 1).symm Z ∉
          allowed (.container U) (-1) (n + 1 + 1) univ := by
        intro hm
        apply hnot
        simpa only [MeasurableEquiv.apply_symm_apply, mem_prod] using
          (free_allowed_split U (n + 1) 1 _).mp hm
      simpa only [MeasurableEquiv.apply_symm_apply] using hcZ.symm.trans (hZ hn)
    have horth (m : ProductIndex (n + 1)) (k : ℕ) :
        inner ℂ (RESID14.tensorVector (productScalar e n m) (e k)) F = 0 := by
      rw [← T.inner_map_map]
      rw [hTF]
      change inner ℂ (THW079.tensorConfig (.container U) (n + 1) 1
        (e k) (productScalar e n m)) f = 0
      have h := ho (Fin.snoc m k)
      simpa only [productScalar, Fin.init_snoc, Fin.snoc_last] using h
    have hF : F = 0 := tensor_separates_supported
      (allowed (.container U) (-1) (n + 1) univ)
      (allowed (.container U) (-1) 1 univ)
      (productScalar e n) e (fun f hf ho => ih f hf ho) hbase F hsupport horth
    exact T.symm.injective (hF.trans (map_zero T.symm).symm)

theorem SupportedTensorTotalStatement_holds : SupportedTensorTotalStatement := by
  intro U hU e _ hc n u hu
  let P := THW018.carrierSubmodule (.container U) (-1) (n + 1) false
  have hsupport (k : ℕ) : ∀ᵐ X ∂configLaw (.container U) 1,
      X ∉ allowed (.container U) (-1) 1 univ → e k X = 0 := by
    apply (THW018.scalarCarrier_subset_physicalScalar (.container U) hU (-1) 1 true ?_).1
    rw [← hc]
    exact subset_closure (Submodule.subset_span (mem_range_self k))
  apply mem_closedSpan_of_separating P (Submodule.isClosed_topologicalClosure _) _ ?_ ?_ ?_
  · intro m
    apply (THW018.mem_carrierSubmodule _ _ _ _ _).mpr
    exact THW018.container_labelled_density U hU (-1) (n + 1)
      (productScalar_supported U e hsupport n m)
  · intro f hf horth
    apply productScalar_separates U hU e hc n f ?_ horth
    exact (THW018.scalarCarrier_subset_physicalScalar (.container U) hU (-1) (n + 1) false
      ((THW018.mem_carrierSubmodule _ _ _ _ _).mp hf)).1
  · apply (THW018.mem_carrierSubmodule _ _ _ _ _).mpr
    exact subset_closure ⟨u, subset_closure hu, rfl⟩

end SFLean.Full.W.RESID323
