module

public import SFLean.W.SLW033.BridgeFacts
public import SFLean.Full.Slabs.KernelProofs
public import OAI.Analysis.HardSphere.Kernels.KernelPi

@[expose] public section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW033
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

theorem rawSlab_eq_mass_smul (G : Gas N X) (s : Duration) (c : Config N X × Config N X)
    (hfinite : kernelMass G s c ≠ ⊤) :
    rawSlab G s c = kernelMass G s c • slabLaw G s c := by
  by_cases hzero : kernelMass G s c = 0
  · rw [hzero, zero_smul]
    exact Measure.measure_univ_eq_zero.mp hzero
  · rw [slabLaw, ite_eq_right (not_or.mpr ⟨hzero, hfinite⟩), smul_smul,
      ENNReal.mul_inv_cancel hzero hfinite, one_smul]

theorem rawProduct_eq_mass_smul (G : Gas N X) (β δ : Duration)
    (hfinite : ∀ (s : Duration) (c), kernelMass G s c ≠ ⊤)
    (c : Cuts N X β δ) :
    rawProduct G β δ c =
      (∏ j, kernelMass G (slabDuration β δ j) (adjacentCuts β δ j c)) •
        conditionalProduct G β δ c := by
  let : ∀ j : Fin (slabCount β δ),
      IsFiniteMeasure (rawSlab G (slabDuration β δ j) (adjacentCuts β δ j c)) :=
    fun j => ⟨(hfinite _ _).lt_top⟩
  let : ∀ j : Fin (slabCount β δ),
      IsProbabilityMeasure (slabLaw G (slabDuration β δ j) (adjacentCuts β δ j c)) :=
    fun _ => SFLean.Full.Slabs.slabLaw_probability _ _ _
  unfold rawProduct conditionalProduct
  apply Measure.pi_eq
  intro E _
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  conv_rhs => rw [rawSlab_eq_mass_smul G _ _ (hfinite _ _)]
  rfl

theorem conditionalProduct_measurable (G : Gas N X) (β δ : Duration)
    (hraw : ∀ s : Duration, Measurable (rawSlab G s)) :
    Measurable (conditionalProduct G β δ) := by
  let κ (j : Fin (slabCount β δ)) : Kernel (Cuts N X β δ) (Slab N X) :=
    ⟨fun c => slabLaw G (slabDuration β δ j) (adjacentCuts β δ j c),
      (SFLean.Full.Slabs.slabLaw_measurable G _ (hraw _)).comp
        ((measurable_pi_apply j).prodMk (measurable_pi_apply (nextIndex j)))⟩
  let : ∀ j, IsMarkovKernel (κ j) := fun j =>
    ⟨fun c => SFLean.Full.Slabs.slabLaw_probability G _ _⟩
  have heq : conditionalProduct G β δ =
      fun c => OAI.HardSphere.Comparison.finiteKernelPi κ c := by
    funext c
    rw [OAI.HardSphere.Comparison.finiteKernelPi_apply]
    rfl
  rw [heq]
  exact (OAI.HardSphere.Comparison.finiteKernelPi κ).measurable

theorem graphMeasure_measurable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : A → Measure B) (hf : Measurable f) (hp : ∀ a, IsProbabilityMeasure (f a)) :
    Measurable (fun a => (f a).map (Prod.mk a)) := by
  let κ : Kernel A B := ⟨f, hf⟩
  let : IsMarkovKernel κ := ⟨hp⟩
  have heq : (fun a => (f a).map (Prod.mk a)) =
      fun a => ((Kernel.id : Kernel A A).prod κ) a := by
    funext a
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
    rfl
  rw [heq]
  exact ((Kernel.id : Kernel A A).prod κ).measurable

theorem productDisintegration_of_raw (G : Gas N X) (β δ : Duration)
    (hraw : ∀ s : Duration, Measurable (rawSlab G s))
    (hfinite : ∀ (s : Duration) (c), kernelMass G s c ≠ ⊤) :
    decomposedLaw G β δ = (cutLaw G β δ).bind (fun c =>
      (conditionalProduct G β δ c).map (fun p => (c, p))) := by
  let m (c : Cuts N X β δ) :=
    ∏ j, kernelMass G (slabDuration β δ j) (adjacentCuts β δ j c)
  let q (c : Cuts N X β δ) := (conditionalProduct G β δ c).map (Prod.mk c)
  have hm : Measurable m := by
    apply Finset.measurable_prod
    intro j _
    exact ((Measure.measurable_coe MeasurableSet.univ).comp (hraw _)).comp
      ((measurable_pi_apply j).prodMk (measurable_pi_apply (nextIndex j)))
  have hprob (c : Cuts N X β δ) : IsProbabilityMeasure (conditionalProduct G β δ c) := by
    let : ∀ j : Fin (slabCount β δ),
        IsProbabilityMeasure (slabLaw G (slabDuration β δ j) (adjacentCuts β δ j c)) :=
      fun _ => SFLean.Full.Slabs.slabLaw_probability _ _ _
    unfold conditionalProduct
    infer_instance
  have hq : Measurable q :=
    graphMeasure_measurable _ (conditionalProduct_measurable G β δ hraw) hprob
  have hmq : Measurable (fun c => m c • q c) := by
    apply Measure.measurable_of_measurable_coe
    intro E hE
    exact hm.mul ((Measure.measurable_coe hE).comp hq)
  have hscale (c : Cuts N X β δ) : (rawProduct G β δ c).map (Prod.mk c) =
      m c • q c := by
    rw [rawProduct_eq_mass_smul G β δ hfinite c,
      Measure.map_smul _ measurable_prodMk_left.aemeasurable]
  have hdensity : Measurable (cutDensity G β δ) := hm.const_mul _
  unfold decomposedLaw
  simp_rw [hscale]
  change (G.Z β)⁻¹ • (cutBase G β δ).bind (fun c => m c • q c) =
    (cutLaw G β δ).bind q
  ext E hE
  have hqE : Measurable (fun c => q c E) := (Measure.measurable_coe hE).comp hq
  rw [Measure.smul_apply, smul_eq_mul, Measure.bind_apply hE hmq.aemeasurable,
    Measure.bind_apply hE hq.aemeasurable, cutLaw,
    lintegral_withDensity_eq_lintegral_mul _ hdensity hqE]
  simp only [Measure.smul_apply, smul_eq_mul, Pi.mul_apply, cutDensity]
  have hmE : Measurable (fun c => m c * q c E) := hm.mul hqE
  rw [← lintegral_const_mul _ hmE]
  apply lintegral_congr
  intro c
  exact (mul_assoc _ _ _).symm

theorem ProductDisintegrationStatement_holds :
    SFLean.Full.Slabs.ProductDisintegrationStatement := by
  constructor
  · intro N L a hs β δ _
    exact productDisintegration_of_raw (torusGas N L a) β δ
      (fun s => (RawSlabMeasurableStatement_holds.1 N L a hs).2.2 s |>.1)
      (RawSlabFiniteStatement_holds.1 N L a hs)
  · intro N L a Ω x₀ hs β δ _
    exact productDisintegration_of_raw (containerGas N L a Ω x₀) β δ
      (fun s => (RawSlabMeasurableStatement_holds.2 N L a Ω x₀ hs).2.2 s |>.1)
      (RawSlabFiniteStatement_holds.2 N L a Ω x₀ hs)

end SFLean.Full.W.SLW033
