module

public import SFLean.Full.Slabs.KernelProofs
public import OAI.Analysis.HardSphere.Kernels.KernelPi

@[expose] public section

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW046

open SFLean.Full.Slabs SFLean.Full.Defs.Paths

theorem smul_bind_eq_withDensity_bind {C S : Type*} [MeasurableSpace C] [MeasurableSpace S]
    (μ : Measure C) (κ : C → Measure S) (hκ : Measurable κ)
    (w : C → ℝ≥0∞) (hw : Measurable w) (z : ℝ≥0∞) :
    z • μ.bind (fun c => w c • κ c) = (μ.withDensity (fun c => z * w c)).bind κ := by
  have hκw : Measurable (fun c => w c • κ c) := by
    apply Measure.measurable_of_measurable_coe
    intro E hE
    have hEκ : Measurable (fun c => κ c E) := (Measure.measurable_coe hE).comp hκ
    change Measurable (fun c => w c * κ c E)
    exact hw.fun_mul hEκ
  ext E hE
  have hEκ : Measurable (fun c => κ c E) := (Measure.measurable_coe hE).comp hκ
  rw [Measure.smul_apply, smul_eq_mul, Measure.bind_apply hE hκw.aemeasurable,
    Measure.bind_apply hE hκ.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul μ (hw.const_mul z) hEκ]
  simp only [Pi.mul_apply, Measure.smul_apply, smul_eq_mul]
  rw [← lintegral_const_mul z (hw.fun_mul hEκ)]
  simp only [mul_assoc]

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

theorem rawSlab_eq_mass_smul (G : Gas N X) (s : Duration)
    (c : Config N X × Config N X) (hfin : kernelMass G s c ≠ ⊤) :
    rawSlab G s c = kernelMass G s c • slabLaw G s c := by
  by_cases hz : kernelMass G s c = 0
  · have hr : rawSlab G s c = 0 := Measure.measure_univ_eq_zero.mp hz
    simp [hz, hr]
  · rw [slabLaw, ite_eq_right (not_or.mpr ⟨hz, hfin⟩), smul_smul,
      ENNReal.mul_inv_cancel hz hfin, one_smul]

theorem rawProduct_eq_mass_smul (G : Gas N X) (β δ : Duration)
    (hfin : ∀ (s : Duration) c, kernelMass G s c ≠ ⊤) (c : Cuts N X β δ) :
    rawProduct G β δ c =
      (∏ j, kernelMass G (slabDuration β δ j) (adjacentCuts β δ j c)) •
        conditionalProduct G β δ c := by
  have : ∀ j : Fin (slabCount β δ),
      IsFiniteMeasure (rawSlab G (slabDuration β δ j) (adjacentCuts β δ j c)) :=
    fun j => ⟨(hfin _ _).lt_top⟩
  have : ∀ j : Fin (slabCount β δ),
      IsProbabilityMeasure (slabLaw G (slabDuration β δ j) (adjacentCuts β δ j c)) :=
    fun j => slabLaw_probability G _ _
  unfold rawProduct conditionalProduct
  apply Measure.pi_eq
  intro t _
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have h := congrArg (fun μ : Measure (Slab N X) => μ (t j))
    (rawSlab_eq_mass_smul G (slabDuration β δ j) (adjacentCuts β δ j c) (hfin _ _))
  exact h.symm

theorem conditionalProduct_joint_measurable (G : Gas N X) (β δ : Duration)
    (hraw : ∀ s : Duration, Measurable (rawSlab G s)) :
    Measurable (fun c : Cuts N X β δ =>
      (conditionalProduct G β δ c).map (fun p => (c, p))) := by
  let κ : Fin (slabCount β δ) → Kernel (Cuts N X β δ) (Slab N X) := fun j =>
    (conditionalKernel G (fun s => slabLaw_measurable G s (hraw s)) (slabDuration β δ j)).comap
      (adjacentCuts β δ j)
      ((measurable_pi_apply j).prodMk (measurable_pi_apply (nextIndex j)))
  have : ∀ j, IsMarkovKernel (κ j) := fun j => by
    constructor
    intro c
    exact slabLaw_probability G (slabDuration β δ j) (adjacentCuts β δ j c)
  let η := OAI.HardSphere.Comparison.finiteKernelPi κ
  have heq : ∀ c, η c = conditionalProduct G β δ c := fun c =>
    OAI.HardSphere.Comparison.finiteKernelPi_apply κ c
  have hjoint : (fun c : Cuts N X β δ =>
      (conditionalProduct G β δ c).map (fun p => (c, p))) = (Kernel.id.prod η) := by
    funext c
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, heq]
  rw [hjoint]
  exact Kernel.measurable _

theorem product_disintegration (G : Gas N X) (β δ : Duration)
    (hraw : ∀ s : Duration, Measurable (rawSlab G s))
    (hfin : ∀ (s : Duration) c, kernelMass G s c ≠ ⊤) :
    decomposedLaw G β δ = (cutLaw G β δ).bind (fun c =>
      (conditionalProduct G β δ c).map (fun p => (c, p))) := by
  have hm : Measurable (fun c : Cuts N X β δ =>
      ∏ j, kernelMass G (slabDuration β δ j) (adjacentCuts β δ j c)) := by
    apply Finset.measurable_prod
    intro j _
    exact ((Measure.measurable_coe MeasurableSet.univ).comp (hraw (slabDuration β δ j))).comp
      ((measurable_pi_apply j).prodMk (measurable_pi_apply (nextIndex j)))
  unfold decomposedLaw cutLaw cutDensity
  simp_rw [rawProduct_eq_mass_smul G β δ hfin,
    Measure.map_smul _ measurable_prodMk_left.aemeasurable]
  exact smul_bind_eq_withDensity_bind (cutBase G β δ) _
    (conditionalProduct_joint_measurable G β δ hraw) _ hm _

theorem ProductScalingNodeStatement_holds : SFLean.Full.Slabs.ProductScalingNodeStatement := by
  intro hraw hfin _ _
  constructor
  · intro N L a hs β δ _
    exact product_disintegration (torusGas N L a) β δ
      (fun s => ((hraw.1 N L a hs).2.2 s).1) (hfin.1 N L a hs)
  · intro N L a Ω x₀ hs β δ _
    exact product_disintegration (containerGas N L a Ω x₀) β δ
      (fun s => ((hraw.2 N L a Ω x₀ hs).2.2 s).1) (hfin.2 N L a Ω x₀ hs)

end SFLean.Full.W.SLW046
