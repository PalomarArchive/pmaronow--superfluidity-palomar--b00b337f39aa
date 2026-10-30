module

public import SFLean.W.RESID304.KernelSymmetry
public import SFLean.Full.Contrib.UFK.EuclideanFieldLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK14

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.UFK
open SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rateBridge (κ : ι → ℝ) (t : Duration) (x y : Euclidean ι)
    (b : ι → C(Time, ℝ)) : C(Time, Euclidean ι) :=
  ⟨fun s => WithLp.toLp 2 (fun i =>
    x i + s.val * (y i - x i) + Real.sqrt (2 * κ i * t.val) * b i s), by fun_prop⟩

theorem rateBridge_continuous (κ : ι → ℝ) (t : Duration) (x y : Euclidean ι) :
    Continuous (rateBridge κ t x y) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ι → C(Time, ℝ)) × Time =>
    WithLp.toLp 2 (fun i => x i + z.2.val * (y i - x i) +
      Real.sqrt (2 * κ i * t.val) * z.1 i z.2))
  fun_prop

theorem euclideanKernel_pathLaw (κ : ι → ℝ) (t : Duration)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (V : Euclidean ι → ℝ)
    (hV : Measurable V) (M : ℝ) (hb : ∀ x, |V x| ≤ M)
    (x y : Euclidean ι) :
    euclideanKernel ι κ G V t x y =
      (gaussianDensity ι κ t x y *
        ∫ b, pathWeight G V t (rateBridge κ t x y b) ∂SFLean.Full.W.RESID304.pathLaw ι : ℝ) := by
  let : IsProbabilityMeasure Defs.Paths.noiseLaw := by
    unfold Defs.Paths.noiseLaw
    infer_instance
  have hm : Measurable (fun ω : ι → Defs.Paths.Noise =>
      fun i => Defs.Paths.bridge (ω i)) :=
    Measurable.of_eval fun i => Defs.Paths.measurable_bridge.comp (measurable_pi_apply i)
  have he : (bridgeNoiseLaw ι).map
      (fun ω i => Defs.Paths.bridge (ω i)) = SFLean.Full.W.RESID304.pathLaw ι := by
    unfold bridgeNoiseLaw SFLean.Full.W.RESID304.pathLaw
    rw [Measure.pi_map_pi (fun _ => Defs.Paths.measurable_bridge.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ => Defs.Paths.OAIBridge.bridge_correspondence.2)
  have hf : Measurable (fun b => pathWeight G V t (rateBridge κ t x y b)) :=
    (SFLean.Full.W.HFKA.measurable_pathWeight G hG V hV M hb t).comp
      (rateBridge_continuous κ t x y).measurable
  rw [← he, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  simp only [euclideanKernel]
  congr 2

theorem euclideanKernel_symmetric (κ : ι → ℝ) (t : Duration)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (V : Euclidean ι → ℝ)
    (hV : Measurable V) (M : ℝ) (hb : ∀ x, |V x| ≤ M)
    (x y : Euclidean ι) :
    euclideanKernel ι κ G V t x y = euclideanKernel ι κ G V t y x := by
  rw [euclideanKernel_pathLaw κ t G hG V hV M hb,
    euclideanKernel_pathLaw κ t G hG V hV M hb]
  have hg : gaussianDensity ι κ t x y = gaussianDensity ι κ t y x := by
    simp only [gaussianDensity, sub_sq_comm]
  rw [hg]
  congr 2
  rw [← SFLean.Full.W.RESID304.reverseNoise_preserving (ι := ι) |>.integral_comp'
    (fun b => pathWeight G V t (rateBridge κ t y x b))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro b
  have he : (rateBridge κ t y x (SFLean.Full.W.RESID304.reverseNoise b) :
      Time → Euclidean ι) = fun s => rateBridge κ t x y b
        (OAI.HardSphere.Wiener.reverseTime s) := by
    funext s
    ext i
    change y i + s.val * (x i - y i) + Real.sqrt (2 * κ i * t.val) *
        b i (OAI.HardSphere.Wiener.reverseTime s) =
      x i + (1 - s.val) * (y i - x i) + Real.sqrt (2 * κ i * t.val) *
        b i (OAI.HardSphere.Wiener.reverseTime s)
    ring
  dsimp only
  rw [he, SFLean.Full.W.RESID304.weight_reverse]

theorem EuclideanFieldSymmetryStatement_holds :
    SFLean.Full.Contrib.UFK.EuclideanFieldSymmetryStatement := by
  intro ι _ _ κ hκ G hG hzero V hV M hM hb P hpair hnegative t ht
  by_cases htp : t = 0
  · subst t
    rw [hnegative 0 le_rfl]
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f g
    simp
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm htp)
    have hkernelPairSymmetric (f g : Operators.physicalSpace (euclideanFormDomain ι G)) :
        inner ℂ g (P t f) = inner ℂ (P t g) f := by
      let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by
        unfold euclideanLaw
        infer_instance
      rw [(hpair t htpos f g).2, ← inner_conj_symm (P t g) f,
        (hpair t htpos g f).2, ← integral_conj]
      rw [← integral_prod_swap (fun z : Euclidean ι × Euclidean ι =>
        kernelPair (euclideanLaw ι)
          (euclideanKernel ι κ G V ⟨t, htpos⟩) f g z)]
      apply integral_congr_ae
      have hs := euclideanKernel_symmetric κ ⟨t, htpos⟩ G hG V hV M hb
      have hr (x y : Euclidean ι) : star (euclideanKernel ι κ G V ⟨t, htpos⟩ x y) =
          euclideanKernel ι κ G V ⟨t, htpos⟩ x y := by
        simp [euclideanKernel]
      exact Filter.Eventually.of_forall fun z => by
        simp only [Prod.swap, kernelPair, star_mul, star_star, starRingEnd_apply,
          hr, hs z.2 z.1]
        ring
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f g
    calc
      inner ℂ (P t f) g = star (inner ℂ g (P t f)) := by
        simpa using congrArg star (inner_conj_symm g (P t f))
      _ = star (inner ℂ (P t g) f) := congrArg star (hkernelPairSymmetric f g)
      _ = inner ℂ f (P t g) := by
        simpa using (congrArg star (inner_conj_symm (P t g) f)).symm

end SFLean.Full.W.UFK14
