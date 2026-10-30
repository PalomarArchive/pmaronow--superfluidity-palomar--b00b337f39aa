module

public import SFLean.W.SLW027.Permutations

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW027
open SFLean.Full.Defs.Paths SFLean.Full.Slabs
open ProbabilityTheory

variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

theorem measure_family_smul {w : A → ℝ≥0∞} {ν : A → Measure B}
    (hw : Measurable w) (hν : Measurable ν) : Measurable (fun a => w a • ν a) := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  exact hw.mul ((Measure.measurable_coe hE).comp hν)

theorem kernel_map_parameter (K : Kernel A B) [IsSFiniteKernel K]
    (f : A × B → C) (hf : Measurable f) :
    Measurable (fun a => (K a).map (fun b => f (a,b))) := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  convert (Kernel.measurable_kernel_prodMk_left (κ := K) (hE.preimage hf)) using 1
  funext a
  exact Measure.map_apply (hf.comp measurable_prodMk_left) hE

theorem measure_family_bind (μ : Measure B) [SFinite μ]
    {ν : A × B → Measure C} (hν : Measurable ν) :
    Measurable (fun a => μ.bind (fun b => ν (a,b))) := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  convert ((Measure.measurable_coe hE).comp hν).lintegral_prod_right' (ν := μ) using 1
  funext a
  exact Measure.bind_apply hE (hν.comp measurable_prodMk_left).aemeasurable

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def rawKernel (G : Gas N X)
    (K : Kernel (Config N X × Config N X) (SlabPath N X)) [IsSFiniteKernel K]
    (hS : MeasurableSet G.survival) : Kernel (Config N X × Config N X) (Slab N X) :=
  (Kernel.sum (fun π : Equiv.Perm (Fin N) =>
    ((K.comap (fun c => (c.1, fun i => c.2 (π i))) (by fun_prop)).restrict hS).map
      (fun x => ((⟨π, π.bijective⟩ : PermCode N), x)))).withDensity
    (fun _ _ => (N.factorial : ℝ≥0∞)⁻¹)

theorem rawKernel_sfinite (G : Gas N X)
    (K : Kernel (Config N X × Config N X) (SlabPath N X)) [IsSFiniteKernel K]
    (hS : MeasurableSet G.survival) : IsSFiniteKernel (rawKernel G K hS) := by
  unfold rawKernel
  apply Kernel.IsSFiniteKernel.withDensity
  intro _ _
  simp only [ne_eq, ENNReal.inv_eq_top, Nat.cast_eq_zero]
  exact Nat.factorial_ne_zero N

theorem rawKernel_apply (G : Gas N X) (s : Duration)
    (K : Kernel (Config N X × Config N X) (SlabPath N X)) [IsSFiniteKernel K]
    (heq : ∀ c, K c = G.bridge s c.1 c.2) (hS : MeasurableSet G.survival)
    (c : Config N X × Config N X) : rawKernel G K hS c = rawSlab G s c := by
  rw [rawKernel, Kernel.withDensity_apply _ measurable_const, withDensity_const]
  simp only [Kernel.sum_apply, rawSlab]
  congr 1
  congr 1
  funext π
  rw [Kernel.map_apply _ (by fun_prop), Kernel.restrict_apply, Kernel.comap_apply, heq]

theorem rawSlab_path_apply (G : Gas N X) (s : Duration)
    (Y Z : Config N X) (E : Set (SlabPath N X)) (hE : MeasurableSet E) :
    rawSlab G s (Y,Z) (Prod.snd ⁻¹' E) = (N.factorial : ℝ≥0∞)⁻¹ *
      ∑ π : Equiv.Perm (Fin N), ((G.bridge s Y (fun i => Z (π i))).restrict G.survival) E := by
  simp only [rawSlab, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply _ (hE.preimage measurable_snd), tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [Measure.map_apply (by fun_prop) (hE.preimage measurable_snd)]
  rfl

end SFLean.Full.W.SLW027
