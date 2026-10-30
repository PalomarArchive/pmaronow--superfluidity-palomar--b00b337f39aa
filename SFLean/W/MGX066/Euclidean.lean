module

public import SFLean.W.MGX066.Chart
public import SFLean.W.PATH008.KernelMeasurable
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX066
open SFLean.Full.Defs SFLean.Full.Magnetic

attribute [local irreducible] Paths.euclideanBridge Paths.normalizedEuclideanBridge
  bridgeMultiplier endpointKernel

theorem integral_bind {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (K : A → Measure B) (hK : Measurable K) (f : B → ℂ)
    (hf : Integrable f (μ.bind K)) :
    (∫ z, f z ∂μ.bind K) = ∫ a, ∫ z, f z ∂K a ∂μ := by
  let κ : ProbabilityTheory.Kernel A B := ⟨K,hK⟩
  exact ProbabilityTheory.Kernel.integral_comp (κ := ProbabilityTheory.Kernel.const Unit μ)
    (η := κ) (a := ()) hf

theorem endpointKernel_convolution (h5 : N5BridgeAdditivityStatement)
    (h1 : N1BorelStatement) (p : Problem) (hp : Valid p)
    (s t : Duration) (X Y : Paths.Start p.N) :
    endpointKernel p (Paths.addDuration s t) X Y =
      ∫ Z, endpointKernel p s X Z * endpointKernel p t Z Y ∂Paths.configurationLebesgue p.N := by
  let M := Paths.euclideanBridge p.N (Paths.addDuration s t) X Y
  let F : Paths.SplitSpace p.N → ℂ :=
    fun q => bridgeMultiplier p s q.2.1 * bridgeMultiplier p t q.2.2
  let K := fun Z => ((Paths.euclideanBridge p.N s X Z).prod
    (Paths.euclideanBridge p.N t Z Y)).map (Prod.mk Z)
  have hs := measurable_bridgeMultiplier h1 p hp s
  have ht := measurable_bridgeMultiplier h1 p hp t
  have hF : Measurable F :=
    (hs.comp (measurable_fst.comp measurable_snd)).mul
      (ht.comp (measurable_snd.comp measurable_snd))
  have hK : Measurable K := SFLean.Full.W.PATH012.measurable_family_attach
    (SFLean.Full.W.PATH012.measurable_family_prod
      ((SFLean.Full.W.PATH008.EuclideanKernelMeasurableStatement_holds p.N s).of_uncurry_left)
      ((SFLean.Full.W.PATH008.EuclideanKernelMeasurableStatement_holds p.N t).of_uncurry_right)
      (fun Z => SFLean.Full.W.PATH012.euclideanBridge_finite p.N s X Z)
      (fun Z => SFLean.Full.W.PATH012.euclideanBridge_finite p.N t Z Y))
    (fun Z => by
      letI := SFLean.Full.W.PATH012.euclideanBridge_finite p.N s X Z
      letI := SFLean.Full.W.PATH012.euclideanBridge_finite p.N t Z Y
      infer_instance)
  have he : M.map (Paths.splitEuclidean p.N s t) =
      (Paths.configurationLebesgue p.N).bind K :=
    SFLean.Full.W.PATH018.euclidean_split p.N s t X Y
  have hi : Integrable F (M.map (Paths.splitEuclidean p.N s t)) := by
    letI : IsFiniteMeasure M := SFLean.Full.W.PATH012.euclideanBridge_finite
      p.N (Paths.addDuration s t) X Y
    apply Integrable.of_bound hF.aestronglyMeasurable
      (Real.exp (s.val*p.bound) * Real.exp (t.val*p.bound))
    apply ae_of_all
    intro q
    rw [norm_mul]
    exact mul_le_mul (bridgeMultiplier_bound p hp s q.2.1)
      (bridgeMultiplier_bound p hp t q.2.2) (norm_nonneg _) (Real.exp_pos _).le
  calc
    endpointKernel p (Paths.addDuration s t) X Y =
        ∫ q, F q ∂M.map (Paths.splitEuclidean p.N s t) := by
      rw [endpointKernel, integral_map (SFLean.Full.W.PATH012.continuous_splitEuclidean p.N s t).measurable.aemeasurable
        hF.aestronglyMeasurable]
      exact integral_congr_ae (ae_bridgeMultiplier_split h5 p hp s t X Y)
    _ = ∫ q, F q ∂(Paths.configurationLebesgue p.N).bind K := by rw [he]
    _ = ∫ Z, ∫ q, F q ∂K Z ∂Paths.configurationLebesgue p.N :=
      integral_bind _ K hK F (he ▸ hi)
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro Z
      change (∫ q, F q ∂((Paths.euclideanBridge p.N s X Z).prod
        (Paths.euclideanBridge p.N t Z Y)).map (Prod.mk Z)) =
          endpointKernel p s X Z * endpointKernel p t Z Y
      letI := SFLean.Full.W.PATH012.euclideanBridge_finite p.N s X Z
      letI := SFLean.Full.W.PATH012.euclideanBridge_finite p.N t Z Y
      rw [integral_map measurable_prodMk_left.aemeasurable hF.aestronglyMeasurable]
      simpa only [F, endpointKernel] using
        (integral_prod_mul (μ := Paths.euclideanBridge p.N s X Z)
          (ν := Paths.euclideanBridge p.N t Z Y) (bridgeMultiplier p s) (bridgeMultiplier p t))

end SFLean.Full.W.MGX066
