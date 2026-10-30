module

public import OAI.Analysis.HardSphere.Kernels.KernelPi
public import SFLean.Full.Slabs.KernelProofs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.Lemmas

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW035

theorem pi_eval_law {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (j : I) :
    (Measure.pi μ).map (fun p => p j) = μ j :=
  (measurePreserving_eval μ j).map_eq

theorem pi_pair_law {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (j k : I) (hjk : j ≠ k) :
    (Measure.pi μ).map (fun p => (p j, p k)) = (μ j).prod (μ k) := by
  have hi := iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hp := (hi.indepFun hjk).map_prod_eq_prod_map_map
    (measurable_pi_apply j).aemeasurable (measurable_pi_apply k).aemeasurable
  simpa only [pi_eval_law] using hp

open OAI.HardSphere.Comparison

theorem kernelPi_eval {C I : Type*} [MeasurableSpace C] [Fintype I]
    {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    (κ : ∀ i, Kernel C (E i)) [∀ i, IsMarkovKernel (κ i)] (j : I) :
    (finiteKernelPi κ).map (fun p => p j) = κ j := by
  ext c s hs
  rw [Kernel.map_apply _ (measurable_pi_apply j), finiteKernelPi_apply, pi_eval_law]

theorem kernelPi_pair {C I : Type*} [MeasurableSpace C] [Fintype I]
    {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    (κ : ∀ i, Kernel C (E i)) [∀ i, IsMarkovKernel (κ i)]
    (j k : I) (hjk : j ≠ k) :
    (finiteKernelPi κ).map (fun p => (p j, p k)) = (κ j) ×ₖ (κ k) := by
  ext c s hs
  rw [Kernel.map_apply _ ((measurable_pi_apply j).prodMk (measurable_pi_apply k)),
    finiteKernelPi_apply, pi_pair_law _ j k hjk, Kernel.prod_apply]

theorem kernel_prod_as_compProd {C A B : Type*}
    [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]
    (η : Kernel C A) (ζ : Kernel C B) [IsSFiniteKernel η] [IsSFiniteKernel ζ] :
    η ×ₖ ζ = η ⊗ₖ ζ.prodMkRight A := by
  ext c s hs
  rw [Kernel.prod_apply' _ _ _ hs, Kernel.compProd_apply hs]
  rfl

theorem compProd_pair_projection {C E A B : Type*}
    [MeasurableSpace C] [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure C) [SFinite μ] (κ : Kernel C E) [IsMarkovKernel κ]
    (g : E → A) (f : E → B) (hg : Measurable g) (hf : Measurable f)
    (hi : κ.map (fun p => (g p, f p)) = (κ.map g) ×ₖ (κ.map f)) :
    (μ ⊗ₘ κ).map (fun w => ((w.1, g w.2), f w.2)) =
      ((μ ⊗ₘ κ).map (fun w => (w.1, g w.2))) ⊗ₘ (κ.map f).prodMkRight A := by
  have hmap : (μ ⊗ₘ κ).map (fun w => ((w.1, g w.2), f w.2)) =
      (μ ⊗ₘ κ.map (fun p => (g p, f p))).map MeasurableEquiv.prodAssoc.symm := by
    rw [Measure.compProd_map (hg.prodMk hf), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmap, hi, kernel_prod_as_compProd, Measure.compProd_assoc]
  rw [Measure.compProd_map hg]
  rfl

theorem compProd_single_projection {C I : Type*} [MeasurableSpace C] [Fintype I]
    {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : Measure C) [SFinite μ]
    (κ : ∀ i, Kernel C (E i)) [∀ i, IsMarkovKernel (κ i)] (j : I) :
    (μ ⊗ₘ finiteKernelPi κ).map (fun w => (w.1, w.2 j)) = μ ⊗ₘ κ j := by
  rw [← kernelPi_eval κ j, Measure.compProd_map (measurable_pi_apply j)]
  rfl

theorem compProd_distinct_projection {C I : Type*} [MeasurableSpace C] [Fintype I]
    {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : Measure C) [SFinite μ]
    (κ : ∀ i, Kernel C (E i)) [∀ i, IsMarkovKernel (κ i)]
    (j k : I) (hjk : j ≠ k) :
    (μ ⊗ₘ finiteKernelPi κ).map (fun w => ((w.1, w.2 k), w.2 j)) =
      ((μ ⊗ₘ finiteKernelPi κ).map (fun w => (w.1, w.2 k))) ⊗ₘ
        (κ j).prodMkRight (E k) := by
  have hi : (finiteKernelPi κ).map (fun p => (p k, p j)) =
      ((finiteKernelPi κ).map (fun p => p k)) ×ₖ
        ((finiteKernelPi κ).map (fun p => p j)) := by
    rw [kernelPi_eval, kernelPi_eval, kernelPi_pair κ k j hjk.symm]
  simpa only [kernelPi_eval] using compProd_pair_projection μ (finiteKernelPi κ)
    (fun p => p k) (fun p => p j) (measurable_pi_apply k) (measurable_pi_apply j) hi

theorem compProd_independent_projection {C E A B : Type*}
    [MeasurableSpace C] [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure C) [SFinite μ] (κ : Kernel C E) [IsMarkovKernel κ]
    (g : E → A) (f : E → B) (hg : Measurable g) (hf : Measurable f)
    (hi : ∀ c, IndepFun g f (κ c)) :
    (μ ⊗ₘ κ).map (fun w => ((w.1, g w.2), f w.2)) =
      ((μ ⊗ₘ κ).map (fun w => (w.1, g w.2))) ⊗ₘ (κ.map f).prodMkRight A := by
  apply compProd_pair_projection μ κ g f hg hf
  ext c s hs
  rw [Kernel.map_apply _ (hg.prodMk hf), Kernel.prod_apply,
    Kernel.map_apply _ hg, Kernel.map_apply _ hf]
  exact congrArg (fun m : Measure (A × B) => m s)
    ((hi c).map_prod_eq_prod_map_map hg.aemeasurable hf.aemeasurable)

theorem compProd_distinct_map_projection {C I R : Type*}
    [MeasurableSpace C] [Fintype I] [MeasurableSpace R]
    {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : Measure C) [SFinite μ]
    (κ : ∀ i, Kernel C (E i)) [∀ i, IsMarkovKernel (κ i)]
    (j k : I) (hjk : j ≠ k) (f : E k → R) (hf : Measurable f) :
    (μ ⊗ₘ finiteKernelPi κ).map (fun w => ((w.1, f (w.2 k)), w.2 j)) =
      ((μ ⊗ₘ finiteKernelPi κ).map (fun w => (w.1, f (w.2 k)))) ⊗ₘ
        (κ j).prodMkRight R := by
  have hi c : IndepFun (fun p => f (p k)) (fun p => p j) ((finiteKernelPi κ) c) := by
    rw [finiteKernelPi_apply]
    have h := iIndepFun_pi (μ := fun i => κ i c) (X := fun _ => id)
      (fun _ => aemeasurable_id)
    exact (h.indepFun hjk.symm).comp hf measurable_id
  simpa only [kernelPi_eval] using compProd_independent_projection μ (finiteKernelPi κ)
    (fun p => f (p k)) (fun p => p j) (hf.comp (measurable_pi_apply k))
    (measurable_pi_apply j) hi

theorem compProd_constant_projection {C I R : Type*}
    [MeasurableSpace C] [Fintype I] [MeasurableSpace R]
    {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : Measure C) [SFinite μ]
    (κ : ∀ i, Kernel C (E i)) [∀ i, IsMarkovKernel (κ i)] (j : I) (r : R) :
    (μ ⊗ₘ finiteKernelPi κ).map (fun w => ((w.1, r), w.2 j)) =
      ((μ ⊗ₘ finiteKernelPi κ).map (fun w => (w.1, r))) ⊗ₘ
        (κ j).prodMkRight R := by
  simpa only [kernelPi_eval] using compProd_independent_projection μ (finiteKernelPi κ)
    (fun _ => r) (fun p => p j) measurable_const (measurable_pi_apply j)
    (fun _ => indepFun_const_left r _)

theorem bind_attach_eq_compProd {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ : Measure C) [SFinite μ] (κ : Kernel C E) [IsMarkovKernel κ] :
    μ.bind (fun c => (κ c).map (fun p => (c, p))) = μ ⊗ₘ κ := by
  have hK : (fun c => (κ c).map (fun p => (c, p))) =
      (fun c => (Kernel.id ×ₖ κ) c) := by
    funext c
    ext s hs
    rw [Kernel.id_prod_apply' κ c hs, Measure.map_apply measurable_prodMk_left hs]
  rw [hK]
  exact (Measure.compProd_eq_comp_prod μ κ).symm

end SFLean.Full.W.SLW035
