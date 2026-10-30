module

public import SFLean.Full.Slabs.Refinements
public import OAI.Analysis.HardSphere.Kernels.KernelPi
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Independence.Basic

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.SLW051

variable {A E B F I : Type*} [MeasurableSpace A] [MeasurableSpace E]
  [MeasurableSpace B] [MeasurableSpace F]

lemma joint_bind (μ : Measure A) [SFinite μ] (κ : Kernel A E) [IsSFiniteKernel κ] :
    μ.bind (fun a => (κ a).map (Prod.mk a)) = μ ⊗ₘ κ := by
  rw [Measure.compProd_eq_comp_prod]
  congr 1
  funext a
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]

lemma kernel_prod_compProd (κ : Kernel A B) (ν : Kernel A F)
    [IsSFiniteKernel κ] [IsSFiniteKernel ν] :
    κ ⊗ₖ ν.prodMkRight B = κ ×ₖ ν := by
  ext a s hs
  rw [Kernel.compProd_apply hs, Kernel.prod_apply' _ _ _ hs]
  rfl

lemma joint_pair (μ : Measure A) [SFinite μ] (κ : Kernel A E)
    [IsSFiniteKernel κ] (ν : Kernel A F) [IsSFiniteKernel ν]
    (g : E → B) (f : E → F) (hg : Measurable g) (hf : Measurable f)
    (hind : ∀ a, (κ a).map (fun p => (g p, f p)) =
      ((κ a).map g).prod (ν a)) :
    (μ ⊗ₘ κ).map (fun w => ((w.1, g w.2), f w.2)) =
      (μ ⊗ₘ κ).map (fun w => (w.1, g w.2)) ⊗ₘ ν.prodMkRight B := by
  have hk : κ.map (fun p => (g p, f p)) = (κ.map g) ⊗ₖ ν.prodMkRight B := by
    rw [kernel_prod_compProd]
    ext a : 1
    rw [Kernel.map_apply _ (hg.prodMk hf), Kernel.prod_apply,
      Kernel.map_apply _ hg]
    exact hind a
  calc
    _ = (μ ⊗ₘ κ.map (fun p => (g p, f p))).map
        MeasurableEquiv.prodAssoc.symm := by
      rw [Measure.compProd_map (hg.prodMk hf),
        Measure.map_map (by fun_prop) (measurable_id.prodMap (hg.prodMk hf))]
      rfl
    _ = (μ ⊗ₘ κ.map g) ⊗ₘ ν.prodMkRight B := by
      rw [hk, Measure.compProd_assoc]
    _ = _ := by rw [Measure.compProd_map hg]; rfl

lemma joint_single (μ : Measure A) [SFinite μ] (κ : Kernel A E)
    [IsMarkovKernel κ] (ν : Kernel A F) [IsSFiniteKernel ν]
    (f : E → F) (hf : Measurable f)
    (hmarg : ∀ a, (κ a).map f = ν a) :
    (μ ⊗ₘ κ).map (fun w => (w.1, f w.2)) =
      (μ ⊗ₘ κ).map Prod.fst ⊗ₘ ν := by
  have hk : κ.map f = ν := by
    ext a : 1
    rw [Kernel.map_apply _ hf]
    exact hmarg a
  change (μ ⊗ₘ κ).map (Prod.map id f) = (μ ⊗ₘ κ).fst ⊗ₘ ν
  rw [← Measure.compProd_map hf, hk, Measure.fst_compProd]

lemma pi_pair [Fintype I] (μ : I → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (j k : I) (hjk : j ≠ k) (g : E → B) (hg : Measurable g) :
    (Measure.pi μ).map (fun p => (g (p k), p j)) =
      ((Measure.pi μ).map (fun p => g (p k))).prod (μ j) := by
  have hi := (iIndepFun_pi (μ := μ) (X := fun _ => id)
    (fun _ => aemeasurable_id)).indepFun hjk.symm
  have h := (hi.comp hg measurable_id).map_prod_eq_prod_map_map
    (hg.comp (measurable_pi_apply k)).aemeasurable (measurable_pi_apply j).aemeasurable
  simpa only [Function.comp_def, id_eq, (measurePreserving_eval μ j).map_eq] using h

end SFLean.Full.W.SLW051
